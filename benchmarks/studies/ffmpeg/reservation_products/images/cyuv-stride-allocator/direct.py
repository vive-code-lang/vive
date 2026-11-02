"""Observe one complete directly linked AVCodec clock and its original pixel check."""
from pathlib import Path
import json
import os
import subprocess
import sys

ratio,*command = sys.argv[1:]
ns,reps,checked,size = map(int,subprocess.check_output(command,env=os.environ|{'VIVE_GRID_RATIO':ratio}).split())
if size!=Path(command[8]).stat().st_size or checked!=(reps+2 if int(command[6]) else 3):
    raise ValueError('the directly linked AVCodec frame check changed')
print(json.dumps(dict(operation_ns=ns,registered_frames=reps,verified_frames=checked,pixel_bytes=size)))
