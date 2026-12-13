"""Check dynamic admission and replay real FIFO deliveries to two live Core workers."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--core", type=Path, default=here.parents[2])
parser.add_argument("--lean", default=shutil.which("lean") or "lean")
parser.add_argument("--out", type=Path)
args = parser.parse_args()
core = args.core.resolve()
out = (args.out or Path(tempfile.mkdtemp(prefix="vive-admission-"))).resolve()
out.mkdir(parents=True, exist_ok=True)
commands = []


def run(name, cmd, refusal=None, env=None):
    cmd = list(map(str, cmd))
    with subprocess.Popen(cmd, cwd=here, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as proc:
        try:
            stdout, stderr = proc.communicate(timeout=60)
        except subprocess.TimeoutExpired:
            proc.kill()
            stdout, stderr = proc.communicate()
        commands.append(dict(name=name, argv=cmd, cwd=str(here), pid=proc.pid, exit=proc.returncode,
                             stdout=stdout, stderr=stderr))
    (out/"commands.json").write_text(json.dumps(commands, indent=2) + "\n")
    if proc.returncode != int(refusal is not None) or (refusal and refusal not in stdout + stderr):
        raise RuntimeError(f"{name}: {stdout}\n{stderr}")
    return stdout


proof = run("kernel", [args.lean,"-R",here,here/"Admission.lean"],
            env=dict(os.environ, LEAN_PATH=str(core/".lake/build/lib/lean"), LEAN_NUM_THREADS="1"))
assert "sorryAx" not in proof and "DynamicAdmission.each_issued" in proof
source = here/"route.vive"
tools = core/".lake/build/bin"
run("check", [tools/"vive","check",source])
bad = out/"lost.vive"
code = source.read_text().splitlines()
_, library, selections = code[0].split('"')
code[0] = f'import "{os.path.relpath(here / library, out)}"{selections}'
miss = code.index("missed:") + 1
code[miss:miss + 1] = ["  drop wait", "  return err"]
bad.write_text("\n".join(code) + "\n")
run("discard-pending", [tools/"vive","check",bad], "'Pending' has no implicit disposer")
export = [tools/"nativeC","export",source,"drive","vive_route"]
run("no-foreign-grant", export, "requires host trust")
generated = out/"drive.c"
generated.write_text(run("emit", [*export,"--trust-foreign-module",source]))
for profile, cc, flags in [("ordinary","clang-18",["-O3"]),
                          ("sanitized","gcc-13",["-O1","-fsanitize=address,undefined",
                                                 "-fno-sanitize-recover=all","-no-pie"])]:
    obj = out/(profile + ".o")
    exe = out/profile
    build = [cc,"-std=c11",*flags,"-I",core/"runtime"]
    run(profile+"-compile", [*build,"-include",here/"tracked.h","-c",generated,"-o",obj])
    run(profile+"-link", [*build,obj,here/"native.c",core/"runtime/runtime.c","-pthread","-o",exe])
    for mode in ("direct","forward","stale","retired","denied","relabel"):
        for order in (0,1):
            print(profile, run(f"{profile}-{mode}-{order}", [exe,mode,order]).strip())
print(out)
