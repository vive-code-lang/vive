"""Compare both planar output files, the drain status, and retained-buffer counters."""
from pathlib import Path
import struct
import subprocess
import sys

argv = sys.argv[1:]
status = subprocess.check_output(argv)
if b'status=-541478725' not in status:
    raise ValueError('expected the complete original EOF drain')
for value in [status,*[Path(argv[-2]+'.'+str(ch)).read_bytes() for ch in range(2)]]:
    sys.stdout.buffer.write(struct.pack('<Q',len(value))+value)
