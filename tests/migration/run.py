"""Replay independent draft outcomes through migration, Reference and native code."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from scripts.migrate491.driver import main, observer


OUTCOMES = {"packed": 3082, "bindings": 524, "numbers": 260, "receivers": 45, "call_order": 11, "conditions": 30}


def run(*args):
    p = subprocess.run(args, capture_output=True, text=True)
    if p.returncode:
        errors = [s for s in p.stderr.splitlines() if not s.startswith("VIVE491 ")]
        raise RuntimeError(p.stdout + "\n".join(errors))
    return json.loads(p.stdout)


def packages(work, draft, vive):
    helper, app = work / "helper", work / "app"
    helper.mkdir()
    app.mkdir()
    (helper / "vive.toml").write_text('[package]\nname = "helper"\nversion = "1"\n')
    (app / "vive.toml").write_text('[package]\nname = "app"\nversion = "1"\n'
                                   '[dependencies]\nhelper = { path = "../helper" }\n')
    (helper / "lib.vive").write_text("fn bump(x:u8) -> u8 => x + 1\n")
    (app / "lib.vive").write_text("fn main():word => word(bump(73)?)?\n")
    if main(["--write", str(app)], draft=draft, vive=vive):
        raise RuntimeError("sibling dependency needs migration review")
    assert run(vive, "run", app, "--entry", "main") == {"status": "ok", "result": 74}


def check(draft, vive):
    with tempfile.TemporaryDirectory() as tmp:
        packages(Path(tmp), draft, vive)
        path = Path(tmp) / "input.vive"
        binary = Path(tmp) / "main"
        for name, word in OUTCOMES.items():
            shutil.copyfile(HERE / (name + ".vive491"), path)
            old = draft / "core/.lake/build/bin/surfaceCompiler"
            for compiler in (old, vive):
                if compiler == vive and main(["--write", str(path)], draft=draft, vive=vive):
                    raise RuntimeError(f"{name} needs migration review")
                result = run(compiler, "run", path, "--entry", "main")
                assert result["status"] == "ok" and result["value"] == word, (name, result)
                run(compiler, "build", path, "-o", binary, "--entry", "main")
                native = run(binary)
                assert native["status"] == "ok" and native["rows"][0]["word"] == word, (name, native)
            print(f"{name} returned {word} on both compilers and both targets.")


if __name__ == "__main__":
    check(observer(), ROOT / "vive")
