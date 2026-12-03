"""Compare ordinary Core, Lean, and unmodified pthread FIFO execution on Linux."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time


here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--core", type=Path, default=here.parents[2])
parser.add_argument("--lean", default=shutil.which("lean"))
parser.add_argument("--out", type=Path, required=True)
args = parser.parse_args()
core = args.core.resolve()
args.out.mkdir(parents=True, exist_ok=True)
lake = Path(args.lean).with_name("lake")
lean_path = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=core, text=True).strip()
env = dict(os.environ, LEAN_PATH=lean_path)
native = core / ".lake/build/bin/nativeC"
records = []


def run(label, command, expected=0):
    argv = list(map(str, command))
    with subprocess.Popen(argv, cwd=core, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True) as process:
        stdout, stderr = process.communicate(timeout=45)
    records.append(dict(label=label, argv=argv, pid=process.pid, exit=process.returncode,
                        stdout=stdout, stderr=stderr))
    assert process.returncode == expected, (label, stdout, stderr)
    return stdout, stderr


def parked(label, executable):
    with subprocess.Popen([executable], env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True) as process:
        proc = Path("/proc") / str(process.pid)
        try:
            deadline = time.monotonic() + 5
            while process.poll() is None and time.monotonic() < deadline:
                where = (proc / "wchan").read_text().strip()
                if "futex" in where:
                    tasks = [int(t.name) for t in (proc / "task").iterdir()]
                    assert tasks == [process.pid], tasks
                    break
                time.sleep(0.005)
            else:
                raise RuntimeError(f"{label} did not enter an observable futex wait")
        finally:
            if process.poll() is None:
                process.terminate()
            stdout, stderr = process.communicate(timeout=5)
        records.append(dict(label=label, argv=[str(executable)], pid=process.pid, exit=process.returncode,
                            wchan=where, tids=tasks, stdout=stdout, stderr=stderr))
        assert process.returncode == -15 and not stdout and not stderr


def result(name, text, good, words):
    value = json.loads(text)
    assert value["status"] == ("ok" if good else "err")
    assert value["channel"] == {"sent": words, "received": words, "discarded": []}
    assert [row["word"] for row in value["rows"]] == ([22, 22] if name == "split" else [11])
    return value


run("source", ["git", "rev-parse", "HEAD"])
run("lean", [args.lean, "--version"])
run("proof", [args.lean, "-R", here, here / "Fifo.lean"])
sources = {"receive-first": here / "receive-first.vive", "send-first": here / "send-first.vive",
           "split": core / "bench/native/channel-stream.vive"}
profiles = {"clang": ["clang-18", "-O3"], "gcc-sanitized": [
    "gcc-13", "-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer", "-no-pie"]}
with tempfile.TemporaryDirectory(prefix="vive-fifo-") as temp:
    temp = Path(temp)
    for name, source in sources.items():
        generated, _ = run(f"emit/{name}", [native, source])
        c_file = temp / f"{name}.c"
        c_file.write_text(generated)
        if name == "receive-first":
            _, message = run(f"reference/{name}", [native, "reference", source], expected=1)
            assert "has not returned after 100000 steps" in message
        else:
            words = [11, 22] if name == "split" else [11]
            reference = result(name, run(f"reference/{name}", [native, "reference", source])[0], True, words)
        if name != "split":
            error = result(name, run(f"reference-error/{name}", [native, "reference", source,
                                                                   "--channel-io-error"])[0], False, [])
        for profile, flags in profiles.items():
            for observe in (False, True):
                tag = f"{name}/{profile}/{'observed' if observe else 'ordinary'}"
                binary = temp / tag.replace("/", "-")
                run(f"compile/{tag}", [*flags, "-std=c11", "-pthread", f"-DVIVE_OBSERVE={int(observe)}",
                                       f"-I{core / 'runtime'}", c_file, core / "runtime/runtime.c", "-o", binary])
                if name == "receive-first":
                    parked(f"wait/{tag}", binary)
                else:
                    output, _ = run(f"success/{tag}", [binary])
                    if observe:
                        assert result(name, output, True, words) == reference
                if name != "split":
                    output, _ = run(f"io-error/{tag}", [binary, "--channel-io-error"],
                                    expected=0 if observe else 1)
                    if observe:
                        assert result(name, output, False, []) == error
(args.out / "commands.json").write_text(json.dumps(records, indent=2) + "\n")
print(f"{len(records)} commands, 4 physical waits, 8 successes and 8 injected I/O refusals")
