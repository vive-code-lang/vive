"""Keep the full observed wire and verify the role-specific historical behavior."""
import json
from pathlib import Path
import subprocess
import sys

name,role,dest,*argv = sys.argv[1:]
wire = subprocess.check_output(argv)
Path(dest).write_bytes(wire)
expected = json.loads(Path(__file__).with_name('observations.json').read_text())[name][role]
if wire!=expected.encode():
    raise ValueError(f'{name} {role} differs from its original registered frame observation')
print(name)
