# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Write the real client's stdout and each complete file witness with its length."""
from pathlib import Path
import struct
import subprocess
import sys

split = sys.argv.index('--')
stdout = subprocess.check_output(sys.argv[split+1:])
for data in [stdout, *[Path(name).read_bytes() for name in sys.argv[1:split]]]:
    sys.stdout.buffer.write(struct.pack('<Q', len(data)))
    sys.stdout.buffer.write(data)
