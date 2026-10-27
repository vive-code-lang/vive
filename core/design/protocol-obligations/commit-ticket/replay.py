"""Check the package boundary, compile the real client, and reopen its journal files."""
import argparse
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
from time import monotonic_ns

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--core", type=Path, default=here.parents[2])
parser.add_argument("--out", type=Path)
parser.add_argument("--lean", default=shutil.which("lean") or "lean")
args = parser.parse_args()
core = args.core.resolve()
out = (args.out or Path(tempfile.mkdtemp(prefix="vive-commit-ticket-"))).resolve()
out.mkdir(parents=True, exist_ok=True)
checker = core / ".lake/build/bin/vive"
native = core / ".lake/build/bin/nativeC"
records = []


def run(label, command, reject=None, env=None, cwd=None):
    command = list(map(str, command))
    start = monotonic_ns()
    with subprocess.Popen(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env, cwd=cwd) as proc:
        try:
            stdout, stderr = proc.communicate(timeout=60)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.communicate()
            raise
    records.append(dict(label=label, argv=command, cwd=str(cwd or Path.cwd()), pid=proc.pid, elapsed_ns=monotonic_ns()-start,
                        exit=proc.returncode, stdout=stdout, stderr=stderr))
    (out / "commands.json").write_text(json.dumps(records, indent=2) + "\n")
    if reject is None:
        if proc.returncode:
            raise RuntimeError(f"{label}: {stdout}\n{stderr}")
    elif proc.returncode != 1 or reject not in stderr + stdout:
        raise RuntimeError(f"{label}: unexpected refusal: {stdout}\n{stderr}")
    return stdout


run("check", [checker, "check", here / "client.vive"])
lean_env = dict(os.environ, LEAN_PATH=str(core / ".lake/build/lib/lean"), LEAN_NUM_THREADS="1")
proof = run("kernel", [args.lean, "-R", here, here/"CommitTicket.lean"], env=lean_env)
assert "sorryAx" not in proof and "resolution call closure" in proof
library = (here / "attempt.vive").read_text()
observe = "  call raw_observe s n applied else waiting"
key = "  call key view s n -> observe observe"
for name, instruction, altered, reason in [
    ("reissuing-resolver", observe, "  call raw_write s n -> again again\nagain:\n" + observe,
     "resolution calls outside its read/receipt family"),
    ("transposed-key", key, "  call key view n s -> observe observe", "different observer or refusal"),
]:
    altered_source = out / name
    altered_source.mkdir(exist_ok=True)
    shutil.copy(here / "CommitTicket.lean", altered_source)
    shutil.copy(here / "client.vive", altered_source)
    assert library.count(instruction) == 1
    (altered_source / "attempt.vive").write_text(library.replace(instruction, altered))
    run(name + "-check", [checker, "check", altered_source/"client.vive"])
    run(name + "-proof", [args.lean, "-R", altered_source, altered_source/"CommitTicket.lean"], reason, lean_env)
rejections = {
    "resubmit": ("in t:CommitTicket next?:CommitTicket r?:Receipt ok r err next",
                 "  call submit t next r ?\n  return ok", "expected Prepared, found CommitTicket"),
    "abort-uncertain": ("in t:CommitTicket ok - err -",
                       "  call abort_fresh t ?\n  return ok", "expected Transaction, found CommitTicket"),
    "discard": ("in t:CommitTicket ok - err -", "  drop t\n  return ok", "dispos"),
    "forget": ("in t:CommitTicket ok - err -", "  return ok", "vacant"),
    "double-delegate": ("in t:CommitTicket ok - err -",
                       "  call delegate t ?\n  call delegate t ?\n  return ok", "not definitely live"),
    "unpack-retry": ("in t:CommitTicket tx?:Transaction ok tx err tx",
                    "  unpack t tx\n  return ok", "private"),
    "invent-receipt": ("in s:word n:word a:word r?:Receipt ok r err r",
                      "  pack r s n a\n  return ok", "private"),
}
for name, (sig, body, reason) in rejections.items():
    unit = out / (name + ".vive")
    unit.write_text(f"import {os.path.relpath(here/'attempt.vive', out)}\nproc misuse {sig}\n{body}\nend\n")
    run(name, [checker, "check", unit], reason)

request = [native, "export", here / "client.vive", "drive", "vive_drive_commit"]
run("no-provider-grant", request, "requires host trust")
run("wrong-provider-grant", [*request, "--trust-foreign-module", here / "client.vive"], "requires host trust")
product = out / "drive.c"
product.write_text(run("emit", [*request, "--trust-foreign-module", here / "attempt.vive"]))
transposed = out / "transposed-key"
swapped = out / "transposed.c"
swapped.write_text(run("transposed-emit", [native, "export", transposed/"client.vive", "drive", "vive_drive_commit",
                                        "--trust-foreign-module", transposed/"attempt.vive"]))
host = (here / "journal.c").read_text()
assert host.count("O_WRONLY | O_CREAT | O_EXCL") == 1
permissive = out / "permissive.c"
permissive.write_text(host.replace("O_WRONLY | O_CREAT | O_EXCL", "O_WRONLY | O_CREAT"))
for profile, cc, flags in [("ordinary", "clang-18", ["-O3"]),
                          ("c-san", "gcc-13", ["-O1", "-fsanitize=address,undefined",
                                              "-fno-sanitize-recover=all", "-no-pie"])]:
    exe = out / profile
    run(profile + "-build", [cc, "-std=c11", *flags, "-pthread", "-I", core / "runtime", product,
                            here / "journal.c", "-Wl,--wrap=fdatasync", "-o", exe])
    print(profile + "\n" + run(profile + "-journal", [exe]), end="")
    bad = out / (profile + "-permissive")
    run(profile + "-permissive-build", [cc, "-std=c11", *flags, "-pthread", "-I", core/"runtime",
                                        product, permissive, "-Wl,--wrap=fdatasync", "-o", bad])
    path = out / (profile + "-claimed")
    path.write_bytes(struct.pack("=Q", 0))
    path.with_name(path.name + ".7.claim").touch()
    for arm, binary, expected in [("exclusive",exe,"ok=0 issues=0 output=53 fresh=0 trace=b"),
                                   ("permissive",bad,"ok=1 issues=1 output=1 fresh=124 trace=BPW")]:
        line = run(profile + "-" + arm + "-claim", [binary,"observe-claim",path.name,1,7,"control"], cwd=out)
        assert line.strip() == "claim-probe " + expected
        print(arm, line.strip())
    for name, source, reversed_key in [("original",product,0), ("transposed",swapped,1)]:
        pair = out / f"{profile}-{name}-pair"
        run(pair.name + "-build", [cc, "-std=c11", *flags, "-I", core/"runtime",
                                  source, here/"transposed-key.c", "-o", pair])
        for applied in (0, 1):
            case = out / f"{pair.name}-{applied}"
            case.mkdir(exist_ok=True)
            print(name, run(case.name, [pair, applied, reversed_key], cwd=case).strip())
print(out)
