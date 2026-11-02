"""Run the original raw encoder callback marker and retain its three complete packets."""
from pathlib import Path
import json
import filecmp
import subprocess
import sys

output = Path(sys.argv[1])
trace = output.with_suffix('.cg')
with output.open('wb') as wire:
    subprocess.run(['valgrind','--tool=callgrind','--collect-atstart=no','--toggle-collect=observed_rawvideo_encode',
                    '--callgrind-out-file='+str(trace),*sys.argv[3:]],stdout=wire,check=True)
if not filecmp.cmp(output,sys.argv[2],shallow=False):
    raise ValueError('the marked encoder changed one of the three complete packets')
instructions, = [int(s.split()[1]) for s in trace.read_text().splitlines() if s.startswith('totals:')]
if instructions<=0:
    raise ValueError('the registered rawvideo encoder marker did not run')
print(json.dumps(dict(callback_ir=instructions,encoded_frames=3,packet_bytes=output.stat().st_size)))
