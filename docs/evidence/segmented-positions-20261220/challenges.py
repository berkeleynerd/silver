"""Synthetic offline controls on copies. These are tests of the research comparisons."""
import contextlib
import io
import json
import lzma

import applications as app
from scripts.check_evidence import EvidenceError
from check import verify


def rejected(label, test):
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            test()
    except (AssertionError, EvidenceError):
        print("rejected", label)
    else:
        raise AssertionError("accepted " + label)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    paired = json.loads(lzma.decompress((app.HERE/"paired/records.json.xz").read_bytes()))
    cases = json.loads(lzma.decompress(app.ARCHIVE.read_bytes()))
    instances = paired["instances"]
    verify("instances", instances)
    a, b = ["obj/gnatprove/main__"+k+".gnat-json" for k in ("first", "second")]
    rejected("exchanged instance orders",
             lambda: verify("instances", instances | {a:instances[b], b:instances[a]}))
    session = "obj/gnatprove/main__first/why3session.xml"
    wrong = instances[session].replace("main__first.gnat-json", "main__second.gnat-json")
    rejected("session names another instance",
             lambda: verify("instances", instances | {session:wrong}))

    def state(data):
        app.check("state", data, paired["collision"])

    saved = cases["state"]
    state(saved)
    rejected("changed source space", lambda: state(saved | {"p.adb": saved["p.adb"]+" "}))
    rejected("missing report", lambda: state({k:v for k,v in saved.items() if k != "p~1.spark"}))
    xml = saved["why3session.xml"]
    rejected("lost fallback", lambda: state(saved | {"why3session.xml":
             xml.replace('status="valid"', 'status="unknown"', 1)}))
    rejected("duplicated lower goal", lambda: state(saved | {"why3session.xml":
             xml.replace("def&#39;vc.1", "def&#39;vc.0")}))
    package = json.loads(saved["p~1.spark"])
    package["proof"][0]["check_tree"].pop()
    rejected("missing split result", lambda: state(saved | {"p~1.spark":json.dumps(package)}))
    # Preserve the report's two checks but collapse their positions like the dump.
    wide = cases["wide"]
    proof = json.loads(wide["p~1.spark"])
    for check in proof["proof"]:
        check["col"] = check["check_col"] = 9
    altered = json.dumps(proof)
    # Change both copies so cross-archive equality alone cannot catch this.
    pair = {"wide":paired["collision"]["wide"] | {"silver-p~1.spark":altered}}
    rejected("collapsed same-line sites",
             lambda: app.check("wide", wide | {"p~1.spark":altered}, pair))
