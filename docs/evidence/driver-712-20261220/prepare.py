"""Materialize only private driver copies with per-copy publication paths."""
from pathlib import Path
import runpy
import shlex
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = HERE.parent / "standalone-policy-710-20261220"
sys.path.insert(0, str(ROOT))
from scripts import bootstrap as boot


def sources(work, variant):
    if variant == "control":
        work.mkdir()
        shutil.copytree(ROOT/"src", work/"src")
        (work/"proof").mkdir()
        shutil.copyfile(ROOT/"proof/silver_proof_containers.gpr",work/"proof/silver_proof_containers.gpr")
    elif variant in ("local", "fault"):
        runpy.run_path(str(BASE/"materialize.py"))["setup"](ROOT, work, "local")
        driver = work/"src/silver.adb"
        lines = driver.read_text().splitlines(keepends=True)
        key = "Silver_Profile.Max_Source_Length"
        assert [i+1 for i,s in enumerate(lines) if key in s] == [67,84,136,290,775]
        lines[66] = lines[66].replace("Observed'Length = "+key,
            "(Observed'Length = "+key+" or else Observed'Length = Silver_Profile.Fixture_Max_Length)")
        for i in (136,290,775):
            lines[i-1] = lines[i-1].replace(key,"Silver_Profile.Fixture_Max_Length")
        driver.write_text("".join(lines))
    else:
        raise ValueError(variant)
    shutil.copyfile(ROOT/"silver.gpr",work/"silver.gpr")


def setup(work, variant, installation):
    assert __debug__
    sources(work, variant)
    host = boot.HostLayout(installation, "linux-x86_64")
    out = boot.HostLayout(work, host.key)
    out.generated.mkdir(parents=True)
    for leaf in ("silver_library_sources.ads","silver_image_config.ads"):
        shutil.copyfile(host.generated/leaf, out.generated/leaf)
    assert (out.generated/"silver_library_sources.ads").read_bytes() == boot.runtime_source_configuration(work/"src")
    expected = boot.build_configuration(host)
    assert (host.generated/"silver_build.ads").read_text() == boot.build_source_configuration(expected)
    local = boot.build_configuration(out)
    for key in ("Image_Gnatprove","Alire_Exec"):
        local[key] = expected[key]
    if variant == "fault":
        local["Alire_Exec"] += "python3 -B " + shlex.quote(str(HERE/"inject.py")) + " "
    (out.generated/"silver_build.ads").write_text(boot.build_source_configuration(local))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    setup(Path(sys.argv[1]).resolve(),sys.argv[2],Path(sys.argv[3]).resolve(strict=True))
