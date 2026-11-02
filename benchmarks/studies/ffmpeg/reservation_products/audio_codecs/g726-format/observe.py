"""Retain direct read and retained-buffer events beside their complete packet bytes."""
import struct
import subprocess
import sys


result=subprocess.run(sys.argv[1:],capture_output=True,check=True)
sys.stdout.buffer.write(struct.pack("<I",len(result.stdout))+result.stdout+result.stderr)
