"""Observe private standalone-reader stages on exact archived #708 inputs."""

from hashlib import sha256
import json
import lzma
from pathlib import Path
import re
import runpy
import subprocess
import sys

NAMES = ("control", "positions", "refined")


def instrument(work):
    def edit(file, *changes):
        path = work / file
        text = path.read_text()
        for old, new in changes:
            if text.count(old) != 1:
                raise ValueError((file, old))
            text = text.replace(old, new)
        path.write_text(text)

    edit("src/silver_output_profile.ads", ("end Silver_Output_Profile;",
         "   procedure Trace_Forms (Source : String);\nend Silver_Output_Profile;"))
    edit("test/read_table.adb", ("         Check (S);", "         Reader.Trace_Forms (S);\n         Check (S);"))
    header = "         declare Body_Start : constant Literal_Position := Take_Token (Text, Header.Position, Is_Keyword);"
    close = "               if Body_Result.Position = 0 or else End_First = 0 or else End_After <= End_First\n                 or else not Equal_Name"
    install = "               return (Outer with delta Position => Following,\n                 Procedures => Procedures.Append"
    end = '                           when Names.Reject_Call => "reject")))));'
    edit("src/silver_output_profile.adb",
         ("with Silver_Profile;", "with Ada.Text_IO;\nwith Silver_Profile;"),
         (header, """         pragma Assert (Header.Procedures.Parameter_Count = 1);
         Ada.Text_IO.Put_Line (Ada.Text_IO.Standard_Error, "HEADER" &
           State.Position'Image & First'Image & After'Image &
           Header.Procedures.Parameters (1).First'Image &
           Header.Procedures.Parameters (1).After'Image & Header.Position'Image);
""" + header),
         (close, """               Ada.Text_IO.Put_Line (Ada.Text_IO.Standard_Error, "CLOSE" &
                 End_First'Image & End_After'Image & Following'Image);
""" + close),
         (install, install.replace("return (", "return Installed : constant Parser_State := (")),
         (end, end[:-1] + """ do
                  declare
                     M : constant Procedures.Metadata := Installed.Procedures;
                     P : constant Procedures.Signature := M.Items (1);
                     F : constant Procedures.Formal := M.Parameters (1);
                     use type Procedures.Effect_Summary;
                  begin
                     pragma Assert (P.Effects = Procedures.No_Effects);
                     Ada.Text_IO.Put_Line (Ada.Text_IO.Standard_Error, "INSTALLED" &
                       Installed.Position'Image & M.Count'Image & M.Parameter_Count'Image &
                       P.Formal_First'Image & P.Count'Image & P.First'Image & P.After'Image &
                       F.First'Image & F.After'Image & " " & F.Mode'Image);
                  end;
               end return;"""),
         ("   end Read_Form;", """   end Read_Form;

   procedure Trace_Forms (Source : String) is
   begin
      pragma Assert (Source'First = 1);
      for Form in Form_Kind loop
         declare
            State : constant Parser_State := Read_Form (Source, Form).State;
            Final : constant Natural :=
              (if State.Position = 0 then 0 else Skip_At (Source, State.Position));
         begin
            if State.Position = 0 then
               pragma Assert (State.Procedures = Procedures.Empty_Metadata);
            end if;
            Ada.Text_IO.Put_Line (Ada.Text_IO.Standard_Error, Form'Image &
              State.Position'Image & Final'Image & State.Procedures.Count'Image &
              State.Procedures.Parameter_Count'Image);
         end;
      end loop;
   end Trace_Forms;"""))


def expected(data, limit):
    # The nine inputs have unambiguous single-line spellings with no comments.
    entry = data.index(b"procedure Update")
    before = data.rindex(b";", 0, entry) + 2
    first = data.index(b"Update", entry) + 1
    formal = data.index(b"X :", entry) + 1
    header = data.index(b")", entry) + 2
    tail = re.search(rb"end (Update|Step|UpdatX);", data)
    closing = tail.start(1) + 1, tail.end(1) + 1, tail.end() + 1
    assert data.count(b"procedure Update") == 1 and data.count(b"X : in out") == 1
    reached = len(data) <= limit
    installed = reached and tail[1] == b"Update"
    ok = installed and data.endswith(b"end Main;\n")
    steps = []
    if reached:
        steps = [f"HEADER {before} {first} {first+6} {formal} {formal+1} {header}",
                 "CLOSE %d %d %d" % closing]
    if installed:
        steps.append(f"INSTALLED {closing[-1]} 1 1 1 1 {first} {first+6} {formal} {formal+1} INPUT_OUTPUT")
    forms = [f"DIRECT_FORM {data.rindex(b';') + 2} {len(data)+1} 1 1" if ok
             else "DIRECT_FORM 0 0 0 0", "ARGUMENT_FORM 0 0 0 0"]
    return steps, forms


def main(work, repo):
    evidence = repo / "docs/evidence/native-positions-708-20261220"
    prepare = runpy.run_path(str(evidence / "variant/prepare.py"))["prepare"]
    refine = runpy.run_path(str(evidence / "refine.py"))["refine"]
    generate = runpy.run_path(str(evidence / "compare.py"))["fixtures"]
    records = json.loads(lzma.decompress((evidence / "records.json.xz").read_bytes()))
    archive = {row[0]: row[1:] for row in records["results"]["comparison"]["rows"]}
    selected = ["archive/4096", "broken/wrong close/4096", "broken/wrong footer/4096"]
    for n in (4265, 4266):
        selected.extend([f"sweep/{n}", f"late/close/{n}", f"late/footer/{n}"])
    fixtures = {label: data for label, data, _ in generate() if label in selected}
    results = {}
    for index, reader in enumerate(NAMES):
        root = work / reader
        prepare(repo, root, reader == "control")
        if reader == "refined":
            refine(root / "src")
        instrument(root)
        subprocess.run(["gprbuild", "-P", root / "harness.gpr", "-p", "-j2",
                        "-XSILVER_HOST=linux-x86_64"], check=True, cwd=root)
        for label in selected:
            data = fixtures[label]
            size, digest, *answers = archive[label]
            assert (len(data), sha256(data).hexdigest()) == (size, digest)
            path = root / (label.replace("/", "_") + ".adb")
            path.write_bytes(data)
            steps, forms = expected(data, 4096 if index == 0 else 4265)
            proc = subprocess.run([root / "bin/read_table", path], cwd=root,
                                  capture_output=True, timeout=60)
            path.with_suffix(".trace").write_bytes(proc.stderr)
            if proc.returncode or proc.stdout != (answers[index] + "\n").encode():
                raise ValueError((reader, label, proc.returncode, proc.stdout, proc.stderr))
            # The unchanged Check invokes both public operations on both
            # string bounds. Check each repeat of the declaration events.
            actual = proc.stderr.decode("ascii").splitlines()
            wanted = steps + forms + steps * 4
            if actual != wanted:
                raise ValueError((reader, label, actual, wanted))
            assert path.read_bytes() == data
            row = results.setdefault(label, dict(sha256=digest))
            row[reader] = dict(events=actual[:len(steps)+2], public=answers[index])
    (work / "observed.json").write_text(json.dumps(results, indent=2) + "\n")
    print(f"Checked {len(selected)} archived inputs on {len(NAMES)} trace builds")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(*map(Path, sys.argv[1:]))
