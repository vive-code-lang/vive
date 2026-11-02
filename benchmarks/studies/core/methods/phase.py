"""Link a historical marked Lean entry to the selected ordinary compiler objects."""
import fcntl
import json
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent


def lake_command(path):
    messages = [row["message"][3:] for row in json.loads(path.read_text())["log"]
                if row["message"].startswith(".> ")]
    command, = messages
    return shlex.split(command)


def build(family, core, toolchain, env, output, unified):
    output.mkdir(parents=True, exist_ok=True)
    source = (HERE / family / "Driver.lean").read_text()
    if unified:
        source = source.replace("Vive.Values", "Vive.Core")
    (output / "Driver.lean").write_text(source)
    generated = output / "Driver.c"
    driver_object = output / "Driver.o"
    marker_object = output / "markers.o"
    executable = output / "phase"
    subprocess.run([toolchain / "bin/lean", "-c", generated, "Driver.lean"],
                   cwd=output, env=env, check=True, stdout=subprocess.PIPE)
    ir = core / ".lake/build/ir"
    compile_command = lake_command(ir / "NativeMain.c.o.export.trace")
    for i, arg in enumerate(compile_command):
        if arg.endswith("/NativeMain.c"):
            compile_command[i] = str(generated)
        elif arg.endswith("/NativeMain.c.o.export"):
            compile_command[i] = str(driver_object)
    subprocess.run(compile_command, cwd=core, env=env, check=True)
    subprocess.run(["clang-18", "-O2", "-fPIC", "-I", toolchain / "include", "-c",
                    HERE / family / "markers.c", "-o", marker_object], check=True)
    link = lake_command(core / ".lake/build/bin/nativeC.trace")
    link[link.index("-o") + 1] = str(executable)
    main = next(i for i, arg in enumerate(link) if arg.endswith("/NativeMain.c.o.export"))
    link[main:main + 1] = [str(driver_object), str(marker_object)]
    subprocess.run(link, cwd=core, env=env, check=True)
    (output / "commands.json").write_text(json.dumps({"compile": compile_command, "link": link}) + "\n")
    return executable



def prepared(family, role, core, toolchain, env, cache, output, unified):
    """Reuse a linked probe for the same SDK and copy its physical products into this run."""
    directory = cache / "marked" / family / role
    directory.mkdir(parents=True, exist_ok=True)
    inputs = [core / ".lake/build/bin/nativeC", HERE / family / "Driver.lean",
              HERE / family / "markers.c", Path(__file__)]
    selection = dict(core=str(core), toolchain=str(toolchain), inputs=[p.stat().st_mtime_ns for p in inputs])
    stamp = directory / "selection.json"
    with (directory / "prepare.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not stamp.is_file() or json.loads(stamp.read_text()) != selection:
            build(family, core, toolchain, env, directory, unified)
            stamp.write_text(json.dumps(selection) + "\n")
        for name in ("Driver.lean", "Driver.c", "Driver.o", "markers.o", "commands.json", "phase"):
            shutil.copy2(directory / name, output / name)
    return output / "phase"


def count(argv, directory, stem, env, marked=False, cwd=None, timing=None):
    tape = directory / (stem + ".callgrind")
    log = directory / (stem + ".log")
    command = ["valgrind", "--tool=callgrind", "--cache-sim=no", "--branch-sim=no"]
    if marked:
        command.append("--instr-atstart=no")
    command.extend(["--callgrind-out-file=" + str(tape), "--log-file=" + str(log), *argv])
    start = time.perf_counter()
    observed = subprocess.run(command, cwd=cwd, env=env, check=True, stdout=subprocess.PIPE).stdout
    if timing is not None:
        timing["callgrind_process_seconds"] = time.perf_counter() - start
    field = "totals" if marked else "summary"
    result = int(re.search(rf"^{field}: (\d+)$", tape.read_text(), re.M).group(1))
    collected = int(re.search(r"Collected\s+: ([0-9,]+)", log.read_text()).group(1).replace(",", ""))
    if result <= 0 or result != collected:
        raise ValueError(f"{stem}: {result} instructions in the profile, {collected} collected")
    return observed, result
