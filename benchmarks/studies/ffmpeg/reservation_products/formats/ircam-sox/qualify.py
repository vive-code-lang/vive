# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compare the returned stream fields, AVIO position and metadata separately from allocator call counts."""
import subprocess
import sys

lines = subprocess.check_output([sys.argv[1], 'header', sys.argv[2], '256', '0', '0']).splitlines()
sys.stdout.buffer.write(lines[0].rsplit(b' ', 1)[0] + b'\n')
if len(lines) == 2:
    sys.stdout.buffer.write(lines[1].rsplit(b'|', 1)[0] + b'\n')
