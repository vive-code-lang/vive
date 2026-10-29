"""Exercise mandatory disposal and a live borrow through the checked public drain API."""
import json
import os
from pathlib import Path
import subprocess
import sys

from client import CORE

issuer, out = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer / '.lake/build/bin'
clients = {
    'abandon': ('disposer', '''proc bad in d:DequeDrain<word> ok - err -
  drop d
  return ok
end'''),
    'implicit-mandatory': ('disposer', '''resource Item payload:owner

proc bad in d:DequeDrain<Item> q?:Deque<Item> ok q err d
  call deque_drain_close<Item> d q ?
  return ok
end'''),
    'borrowed-end': ('live read span or reference', '''proc bad in d:DequeDrain<word> item?:word ok = item err =
  locals view:ref<DequeDrain<word>>
  ref.local view d
  call deque_drain_next_back<word> d item else vacant
  drop view
  return ok
vacant:
  drop view
  return err
end'''),
}
observations = {}
for label, (reason, body) in clients.items():
    source = out / (label + '.vive')
    library = os.path.relpath(CORE / 'std/owned_deque.vive', out)
    source.write_text(f'import {library}\n{body}\n')
    for command, argv in [('check', [bins / 'vive', 'check', source]),
                          ('export', [bins / 'nativeC', 'export', source, 'bad', 'bad'])]:
        result = subprocess.run(argv, capture_output=True, text=True)
        observations[label + '-' + command] = dict(status=result.returncode, stderr=result.stderr)
        (out / 'diagnostics.json').write_text(json.dumps(observations, indent=2) + '\n')
        if result.returncode != 1 or reason not in result.stderr.lower():
            raise ValueError((label, command, result.returncode, result.stderr))
print('Refused three incompatible drain clients through check and native export.')
