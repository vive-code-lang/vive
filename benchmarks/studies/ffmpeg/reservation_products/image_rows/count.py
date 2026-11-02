"""Count only the original signed-16 row symbol on two literal images."""
import json
from pathlib import Path
import subprocess
import sys

binary,pixels,arm,profile=sys.argv[1:]
symbol={"scalar":"fits_scalar_s16","fixed":"vive_fits_s16_fixed"}.get(arm,"vive_fits_decode_row")
mode="scalar" if arm=="scalar" else "vive"
command=["valgrind","--tool=callgrind","--collect-atstart=no","--toggle-collect="+symbol,"--dump-instr=yes",
         "--collect-jumps=yes","--branch-sim=yes","--compress-pos=no","--compress-strings=no",
         "--callgrind-out-file="+profile,binary,pixels,mode,"1","512","nearest","-"]
witness=json.loads(subprocess.check_output(command,stderr=subprocess.DEVNULL))
fields=dict(line.split(": ",1) for line in Path(profile).read_text().splitlines() if line.startswith(("totals: ","events: ")))
events=fields["events"].split()
values=list(map(int,fields["totals"].split()))
assert events[:3]==["Ir","Bc","Bcm"] and all(0<=x<2**63 for x in values) and values[0]>0
counts=dict(zip(events,values))
print(json.dumps({"marked_pixels":524288,"guest_instructions":counts["Ir"],
                  "conditional_branches":counts["Bc"],"conditional_mispredictions":counts["Bcm"],
                  "indirect_branches":counts.get("Bi",0),"indirect_mispredictions":counts.get("Bim",0),
                  "flags":witness["flags"]}))
