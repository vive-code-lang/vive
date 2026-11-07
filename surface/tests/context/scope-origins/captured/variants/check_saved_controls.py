# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Four frozen-receiver literal controls, no worker or campaign execution."""
import copy
import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
SOURCE = 'ea42f7d4ad48ea037c0d6df8c837d7dbd7fecfe7'
HERE = 'surface/tests/context/scope-origins/captured/variants/'
RECIPES = [('facts-bool', 'facts'), ('missing-L37', 'loaded-members'),
           ('partial-fault-facts', 'fault-result-shape'), ('cap-plus-one', 'wire-budget')]

def main():
    root = Path(sys.argv[1]); forbidden = 0
    def audit(event, args):
        nonlocal forbidden
        if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.posix_spawn', 'os.kill', 'os.killpg', 'socket.connect') or event.startswith(('os.exec', 'ctypes.')):
            forbidden += 1; raise RuntimeError('pure controls forbid process/signal/network/foreign calls')
        if event == 'import' and args[0].split('.')[0] in ('surface', 'compiler', 'threading', 'subprocess'):
            forbidden += 1; raise RuntimeError('pure controls forbid target imports')
    sys.addaudithook(audit)
    path = root / HERE / 'receiver.py'; raw = path.read_bytes()
    if hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() != SOURCE:
        raise ValueError('unselected pure receiver source')
    m = dict(__file__=str(path), __name__='saved_variant_control_receiver')
    exec(compile(raw, str(path), 'exec', dont_inherit=True), m)
    r = m['Receiver'](root); results = []
    for label, reason in RECIPES:
        kind = 'fault' if label == 'partial-fault-facts' else 'healthy'
        expected = r.expected_reply('N04-absolute-label', 0, kind)
        encode = lambda v: json.dumps(v, separators=(',', ':'), ensure_ascii=False).encode() + b'\n'
        args = dict(sent_request=r.expected_request('N04-absolute-label'), returncode=0, stderr=b'')
        r.receive('N04-absolute-label', 0, kind, stdout=encode(expected), **args)
        changed = copy.deepcopy(expected)
        if label == 'facts-bool': changed['result']['facts']['site']['ordinal'] = True
        elif label == 'missing-L37': changed['loaded_members'].pop()
        elif label == 'partial-fault-facts': changed['result']['facts'] = {}
        fault = encode(changed)
        if label == 'cap-plus-one': fault += b' ' * (16385 - len(fault))
        try: r.receive('N04-absolute-label', 0, kind, stdout=fault, **args)
        except m['ReceiverError'] as error: m['same'](error.reason, reason, 'causal refusal')
        else: raise RuntimeError('corruption accepted: ' + label)
        results.append(dict(control=label, unchanged_positive='passed', refusal=reason))
    m['same'](forbidden, 0, 'zero forbidden operations')
    print(json.dumps(dict(status='passed-four-pure-variant-data-controls', positives=4, refusals=4,
                         forbidden_operations=forbidden, results=results,
                         limits='Frozen pure receiver literals only; no worker execution, altered producer records or new admission evidence.'), indent=2))

if __name__ == '__main__':
    main()
