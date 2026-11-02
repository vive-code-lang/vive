"""Validate the original wrapped AVCodec frame counts and retain the operation clock."""
from pathlib import Path
import json
import subprocess
import sys

arm,fmt,proof,receipt,*args = sys.argv[1:]
ns,reps,verified,size,*counter = map(int,subprocess.check_output(args).split())
shared = bool(int(args[4]))
if ns<=0 or size!=Path(args[8]).stat().st_size or verified!=(reps+2 if proof=='1' else 3):
    raise ValueError('the registered frame interval or output verification is incomplete')
record = dict(operation_ns=ns,registered_reps=reps,verified_frames=verified,active_plane_bytes=size)
if proof=='1' and arm!='stock':
    planes,gaps,pairs,equal = counter
    expected = (3*verified,3*verified if shared else verified) if fmt=='planar' else (0,0)
    if (pairs,equal)!=expected:
        raise ValueError(f'{arm} changed the checked disjointness calls for {fmt} shared={shared}')
    record.update(plane_calls=planes,gap_calls=gaps,pair_calls=pairs,equal_pitch_calls=equal)
if receipt!='-':
    Path(receipt).write_text(json.dumps(record)+'\n')
print(json.dumps(record))
