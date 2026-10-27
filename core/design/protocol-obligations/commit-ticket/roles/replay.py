"""Compare nominal and word-based adapters in the same native commit-ticket driver."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
example = here.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--core", type=Path, default=here.parents[3])
parser.add_argument("--lean", default=shutil.which("lean") or "lean")
parser.add_argument("--out", type=Path)
args = parser.parse_args()
core = args.core.resolve()
out = (args.out or Path(tempfile.mkdtemp(prefix="vive-nominal-roles-"))).resolve()
out.mkdir(parents=True, exist_ok=True)
checker = core / ".lake/build/bin/vive"
native = core / ".lake/build/bin/nativeC"
commands = []


def run(label, cmd, cwd=out, error=None, env=None):
    cmd = list(map(str, cmd))
    with subprocess.Popen(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
        stdout, stderr = p.communicate()
    commands.append(dict(label=label, argv=cmd, cwd=str(cwd), pid=p.pid, exit=p.returncode,
                         stdout=stdout, stderr=stderr))
    (out/"commands.json").write_text(json.dumps(commands, indent=2) + "\n")
    if p.returncode != int(error is not None) or (error and error not in stdout + stderr):
        raise RuntimeError(f"{label}: {stdout}\n{stderr}")
    return stdout


run("compiler-source", ["git", "-C", core, "rev-parse", "HEAD"])
proof = run("roles", [args.lean, "-R", here, here/"Roles.lean"], env=dict(os.environ,
    LEAN_PATH=str(core/".lake/build/lib/lean"), LEAN_NUM_THREADS="1"))
assert "refuseDifferentRole" in proof and "sorryAx" not in proof

typed = out / "typed"
typed.mkdir(exist_ok=True)
for name in ("client.vive", "attempt.vive"):
    shutil.copy(example/name, typed/name)
run("apply-roles", ["patch", "--batch", "--fuzz=0", "attempt.vive", here/"roles.patch"], cwd=typed)
run("typed", [checker, "check", typed/"client.vive"])
library = (typed/"attempt.vive").read_text()
swaps = {
    "projection": ("call key view s n -> observe observe", "call key view n s -> observe observe"),
    "observation": ("call observe_key s n applied else waiting", "call observe_key n s applied else waiting"),
    "write": ("call write_key s n else uncertain", "call write_key n s else uncertain"),
    "foreign": ("call raw_observe s n applied ?", "call raw_observe n s applied ?"),
}
for name, (call, swapped) in swaps.items():
    directory = out/name
    directory.mkdir(exist_ok=True)
    shutil.copy(typed/"client.vive", directory/"client.vive")
    assert library.count(call) == 1
    (directory/"attempt.vive").write_text(library.replace(call, swapped))
    reason = None if name == "foreign" else "expected SiteId, found RequestNumber"
    run(name, [checker, "check", directory/"client.vive"], error=reason)

products = {}
for name, source in [("original",example),("typed",typed),("foreign",out/"foreign")]:
    product = out / (name + ".c")
    product.write_text(run(name+"-emit", [native, "export", source/"client.vive", "drive", "vive_drive_commit",
                                          "--trust-foreign-module", source/"attempt.vive"]))
    products[name] = product


def text_sections(obj):
    sections = {}
    for line in run(obj.name+"-sections", ["size", "-A", obj]).splitlines():
        if not line.strip().startswith(".text"):
            continue
        section = line.split()[0]
        data = out/(obj.name + section + ".bin")
        run(obj.name+"-bytes", ["objcopy", "--dump-section", f"{section}={data}", obj, out/"dump.o"])
        listing = run(obj.name+"-relocations", ["objdump", "-r", "-j", section, obj])
        relocations = [line.split() for line in listing.splitlines() if line and line[0].isdigit()]
        sections[section] = (data.read_bytes(), relocations)
    return sections


def compare(original, other):
    return {name: original.keys() == other.keys() and all(original[s][i] == other[s][i] for s in original)
            for i, name in enumerate(("bytes", "relocations"))}


rows = []
for cc, flags in [("clang-18",["-O3"]),("clang-18",["-Os"]),("gcc-13",["-O3"]),("gcc-13",["-Os"]),
                  ("gcc-13",["-O1","-fsanitize=address,undefined","-fno-sanitize-recover=all","-no-pie"])]:
    profile = cc + flags[0]
    run(profile+"-version", [cc,"--version"])
    code, journal = {}, {}
    for name, source in products.items():
        stem = profile + "-" + name
        obj = out/(stem + ".o")
        run(stem+"-compile", [cc,"-std=c11",*flags,"-I",core/"runtime","-c",source,"-o",obj])
        code[name] = text_sections(obj)
        if name != "foreign":
            exe = out/(stem + "-journal")
            run(stem+"-build-journal", [cc,"-std=c11",*flags,obj,example/"journal.c","-pthread",
                                       "-Wl,--wrap=fdatasync","-o",exe])
            journal[name] = sorted(run(stem+"-journal",[exe]).splitlines())
        exe = out/(stem + "-pair")
        run(stem+"-build-pair", [cc,"-std=c11",*flags,obj,example/"transposed-key.c","-o",exe])
        for physical in (0,1):
            case = out/(stem + "-" + str(physical))
            case.mkdir(exist_ok=True)
            run(case.name,[exe,physical,int(name == "foreign")],cwd=case)
    assert len(journal["original"]) == 10 and journal["original"] == journal["typed"]
    rows.append(dict(profile=profile, bytes={n:sum(len(b) for b, _ in s.values()) for n,s in code.items()},
                     matches_original={n:compare(code["original"],code[n]) for n in ("typed","foreign")}))
(out/"sizes.json").write_text(json.dumps(rows, indent=2) + "\n")
print(json.dumps(rows, indent=2))
print(out)
