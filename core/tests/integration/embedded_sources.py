"""Exercise a warm compiler build after changing only an embedded Vive file."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

CORE = Path(__file__).resolve().parents[2]


def check_inputs():
    config = tomllib.loads((CORE / "lakefile.toml").read_text())
    library = next(lib for lib in config["lean_lib"] if lib["name"] == "Vive")
    tracked = {CORE / f["path"] for f in config["input_file"] if f["name"] in library["needs"]}
    included = {(module.parent / name).resolve() for module in (CORE / "Vive").rglob("*.lean")
                for name in re.findall(r'\binclude_str\s+"([^"]+\.vive)"', module.read_text())}
    if missing := included - tracked:
        raise ValueError(f"Embedded Vive sources missing from Lake inputs: {sorted(missing)}")


def export(core):
    subprocess.run(["lake", "build", "+NativeMain:olean"], cwd=core, check=True)
    return subprocess.run(["lake", "env", "lean", "--run", "NativeMain.lean", "export",
                           CORE / "spec/examples/utf8-octet-search.vive", "main", "vive_lookup"],
                          cwd=core, capture_output=True, text=True)


def main():
    check_inputs()
    with tempfile.TemporaryDirectory() as tmp:
        core = Path(tmp)
        for name in ("Vive", "std"):
            shutil.copytree(CORE / name, core / name)
        for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json", "NativeMain.lean", "Vive.lean"):
            shutil.copyfile(CORE / name, core / name)
        baseline = export(core)
        baseline.check_returncode()
        lanes = core / "std/word_byte_lanes.vive"
        with lanes.open("a") as out:
            out.write("\ninvalid_embedded_lane_source\n")
        edited = export(core)
        if edited.returncode == 0 or "word_byte_lanes.vive" not in edited.stderr:
            raise AssertionError(f"Warm exporter missed the invalid embedded source: {edited.stderr}")


if __name__ == "__main__":
    main()
