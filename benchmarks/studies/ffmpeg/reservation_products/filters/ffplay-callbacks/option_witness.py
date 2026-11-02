"""Verify FFplay option ownership, every selector byte and checked view boundaries."""
from pathlib import Path
import struct
import subprocess
import sys


program, checked, work, *cost = sys.argv[1:]
folder=Path(work)
folder.mkdir(parents=True,exist_ok=True)
if checked=='1':
    result=subprocess.run([program,'guard'],stdout=subprocess.PIPE,check=True)
    (folder/'guard.txt').write_bytes(result.stdout)
for argv in (['ownership'],['selectors'],cost):
    result=subprocess.run([program,*argv],stdout=subprocess.PIPE,check=True)
    (folder/(argv[0]+'.txt')).write_bytes(result.stdout)
    sys.stdout.buffer.write(struct.pack('<I',len(result.stdout))+result.stdout)
