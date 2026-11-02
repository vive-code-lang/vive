"""Read the marked Ir event and verify the complete original retained-frame witness."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys


action, program, movie, destination, expected = sys.argv[1:]
command = [program,movie]
profile = Path(destination)
if action == "count":
    command = ["valgrind","--quiet","--tool=callgrind","--collect-atstart=no",
               "--trace-children=no","--cache-sim=no","--branch-sim=no",
               "--callgrind-out-file="+str(profile),*command]
held = subprocess.check_output(command)
if hashlib.sha256(held).hexdigest() != expected:
    raise ValueError(f"complete PCM and retained AVFrame differ for {Path(movie).name}")
if action == "qualify":
    sys.stdout.buffer.write(held)
else:
    fields = dict(line.split(": ",1) for line in profile.read_text().splitlines()
                  if line.startswith(("events: ","totals: ")))
    events = dict(zip(fields["events"].split(),map(int,fields["totals"].split())))
    if not 0 < events["Ir"] < 2**63:
        raise ValueError(f"invalid guest instructions in {profile}")
    print(json.dumps({"guest_instructions":events["Ir"],"frames":577,
                      "samples_per_channel":578298,"held_bytes":len(held)}))
