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
out = args.out or Path(tempfile.mkdtemp(prefix="vive-commit-ticket-"))
out.mkdir(parents=True, exist_ok=True)
checker = core / ".lake/build/bin/vive"
native = core / ".lake/build/bin/nativeC"
records = []


def run(label, command, reject=None, env=None):
    command = list(map(str, command))
    start = monotonic_ns()
    with subprocess.Popen(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env) as proc:
        try:
            stdout, stderr = proc.communicate(timeout=60)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.communicate()
            raise
    records.append(dict(label=label, argv=command, pid=proc.pid, elapsed_ns=monotonic_ns()-start,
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
weak = out / "reissuing-resolver"
weak.mkdir(exist_ok=True)
shutil.copy(here / "CommitTicket.lean", weak)
shutil.copy(here / "client.vive", weak)
library = (here / "attempt.vive").read_text()
observe = "  call raw_observe s n applied else waiting"
assert library.count(observe) == 1
(weak / "attempt.vive").write_text(library.replace(
    observe, "  call raw_write s n -> again again\nagain:\n" + observe))
run("reissuing-resolver-check", [checker, "check", weak/"client.vive"])
run("reissuing-resolver-proof", [args.lean, "-R", weak, weak/"CommitTicket.lean"],
    "resolution calls outside its read/receipt family", lean_env)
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
        line = run(profile + "-" + arm + "-claim", [binary,"observe-claim",path,1,7,"control"])
        assert line.strip() == "claim-probe " + expected
        print(arm, line.strip())
print(out)
