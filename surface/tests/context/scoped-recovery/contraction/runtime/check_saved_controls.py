# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Four preregistered literal data faults; no target or campaign import."""
import copy
import hashlib
import json
from pathlib import Path
import runpy
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
EXPECTED_SOURCE = 'a52f4b7131f3261f2180358c12edb586c90cbb82'
RECIPES = [
    ('word-bool', 'native', ('words', 0), True),
    ('sentinel-overwrite', 'native', ('outputs_after', 0), 91),
    ('different-FILE', 'native', ('physical', 'read_and_close_use_exact_opened_file'), False),
    ('CoreFault-instead-of-SourceTrap', 'Reference', ('fault',), 'invented-CoreFault'),
]

def main():
    count = 0
    def audit(event, args):
        nonlocal count
        if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.posix_spawn', 'os.kill', 'os.killpg', 'socket.connect') or event.startswith(('os.exec', 'ctypes.')):
            count += 1; raise RuntimeError('pure controls forbid process/signal/network/foreign call')
        if event == 'import' and args[0].split('.')[0] in ('surface', 'compiler', 'threading', 'subprocess'):
            count += 1; raise RuntimeError('pure controls forbid foreign target/thread/process imports')
    sys.addaudithook(audit)
    source = (HERE / 'check_saved.py').read_bytes()
    if hashlib.sha1(b'blob ' + str(len(source)).encode() + b'\0' + source).hexdigest() != EXPECTED_SOURCE:
        raise ValueError('unknown saved reader source')
    m = runpy.run_path(str(HERE / 'check_saved.py'))
    ob = (HERE / 'OBSERVATIONS.json').read_bytes()
    m['same'](m['blob'](ob), m['OBS'], 'manual pin')
    rows = m['decode'](ob)['rows']; results = []
    for label, backend, path, value in RECIPES:
        row = next(r for r in rows if r['id'].startswith('R07-')) if backend == 'Reference' else rows[0]
        expected = row['expected_reference' if backend == 'Reference' else 'expected_native_REPORT']
        raw = lambda x: (json.dumps(x, separators=(',', ':')) + '\n').encode()
        m['observation'](raw(expected), expected)
        bad = copy.deepcopy(expected); parent = bad
        for key in path[:-1]: parent = parent[key]
        parent[path[-1]] = value
        try: m['observation'](raw(bad), expected)
        except ValueError as e:
            m['same'](str(e), 'complete manual observation including physical/sentinel/events', 'selected refusal')
        else: raise RuntimeError('corruption accepted: ' + label)
        results.append(dict(control=label, unchanged_positive='passed', refusal='complete manual observation including physical/sentinel/events'))
    m['same'](count, 0, 'zero forbidden operations')
    print(json.dumps(dict(status='passed-four-pure-data-controls', positives=4, refusals=4,
                         forbidden_operations=count, results=results,
                         limit='Pure classifier literals only; no mutated producer data or execution authentication.'), indent=2))

if __name__ == '__main__':
    main()
