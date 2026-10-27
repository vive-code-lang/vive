"""Check the package boundary, compile the real client, and reopen its journal files."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--core", type=Path, default=here.parents[2])
parser.add_argument("--out", type=Path)
args = parser.parse_args()
core = args.core.resolve()
out = args.out or Path(tempfile.mkdtemp(prefix="vive-commit-ticket-"))
out.mkdir(parents=True, exist_ok=True)
checker = core / ".lake/build/bin/vive"
native = core / ".lake/build/bin/nativeC"
records = []


def run(label, command, reject=None):
    command = list(map(str, command))
    proc = subprocess.run(command, text=True, capture_output=True, timeout=60)
    records.append(dict(label=label, argv=command, exit=proc.returncode, stdout=proc.stdout, stderr=proc.stderr))
    (out / "commands.json").write_text(json.dumps(records, indent=2) + "\n")
    if reject is None:
        if proc.returncode:
            raise RuntimeError(f"{label}: {proc.stdout}\n{proc.stderr}")
    elif proc.returncode != 1 or reject not in proc.stderr + proc.stdout:
        raise RuntimeError(f"{label}: unexpected refusal: {proc.stdout}\n{proc.stderr}")
    return proc.stdout


run("check", [checker, "check", here / "client.vive"])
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
for profile, cc, flags in [("ordinary", "clang-18", ["-O3"]),
                          ("c-san", "gcc-13", ["-O1", "-fsanitize=address,undefined",
                                              "-fno-sanitize-recover=all", "-no-pie"])]:
    exe = out / profile
    run(profile + "-build", [cc, "-std=c11", *flags, "-pthread", "-I", core / "runtime", product,
                            here / "journal.c", "-Wl,--wrap=fdatasync", "-o", exe])
    print(profile + "\n" + run(profile + "-journal", [exe]), end="")
print(out)
