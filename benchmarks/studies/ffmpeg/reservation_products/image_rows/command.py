"""Time one complete FITS FFmpeg process while receiving its full stdout pipe."""
import json
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

mode, stdin, *command = sys.argv[1:]
data = Path(stdin).read_bytes() if stdin!="-" else None
start = perf_counter_ns()
output = subprocess.check_output(command,input=data)
elapsed = perf_counter_ns()-start
if mode=="qualify":
    sys.stdout.buffer.write(output)
else:
    print(json.dumps({"operation_ns":elapsed,"output_bytes":len(output)}))
