"""Measure only smc_encode_frame and its callees for one complete original movie."""
from pathlib import Path
import filecmp
import json
import subprocess
import sys

symbol,golden,out,*command = sys.argv[1:]
trace = Path(out).with_suffix('.cg')
subprocess.run(['valgrind','--tool=callgrind','--collect-atstart=no','--toggle-collect='+symbol,'--cache-sim=no',
                '--branch-sim=no','--trace-children=no','--callgrind-out-file='+str(trace),*command],check=True)
if not filecmp.cmp(out,golden,shallow=False):
    raise ValueError('the profiled SMC encoder changed the complete MOV')
instructions, = [int(x.split()[1]) for x in trace.read_text().splitlines() if x.startswith('summary:')]
if instructions<=0:
    raise ValueError('the registered SMC encoder marker did not run')
print(json.dumps(dict(callback_ir=instructions,mov_bytes=Path(out).stat().st_size)))
