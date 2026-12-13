"""Exercise mandatory disposal and a live borrow through the checked public drain API."""
import json
from pathlib import Path
import subprocess
import sys

issuer, out = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer / '.lake/build/bin'
clients = {
    'abandon': ('disposer', '''fn bad take d:DequeDrain<word>
  drop d'''),
    'implicit-mandatory': ('disposer', '''resource Item payload:owner

fn bad take d:DequeDrain<Item> -> q:Deque<Item> ! d
  return deque_drain_close(move d)?'''),
    'borrowed-end': ('live read span or reference', '''fn bad edit d:DequeDrain<word> -> item:word
  using view := &d
  item = deque_drain_next_back(edit d)?'''),
}
observations = {}
for label, (reason, body) in clients.items():
    source = out / (label + '.vive')
    source.write_text('import std.owned_deque (Deque, DequeDrain, deque_drain_close, deque_drain_next_back)\n'
                      + body + '\n')
    for command, argv in [('check', [bins / 'vive', 'check', source]),
                          ('export', [bins / 'nativeC', 'export', source, 'bad', 'vive_bad'])]:
        result = subprocess.run(argv, capture_output=True, text=True)
        observations[label + '-' + command] = dict(status=result.returncode, stderr=result.stderr)
        (out / 'diagnostics.json').write_text(json.dumps(observations, indent=2) + '\n')
        if result.returncode != 1 or reason not in result.stderr.lower():
            raise ValueError((label, command, result.returncode, result.stderr))
print('Refused three incompatible drain clients through check and native export.')
