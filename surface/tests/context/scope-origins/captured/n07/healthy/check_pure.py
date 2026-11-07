# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent frozen N07 literals and saved-data corruptions; no target execution."""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--manual', type=Path, required=True)
    args = parser.parse_args()
    forbidden = dict(process=0, language_import=0, encoder_import=0, network=0,
                     thread=0, signal=0, write=0)
    def audit(event, values):
        category = None
        if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.posix_spawn',
                     'os.kill', 'os.killpg') or event.startswith('os.exec'):
            category = 'process'
        elif event == 'import':
            name = values[0].split('.')[0]
            if name in ('surface', 'compiler', 'subprocess', 'threading'):
                category = 'language_import'
            elif name == 'base64':
                category = 'encoder_import'
        elif event.startswith('socket.'):
            category = 'network'
        elif event in ('_thread.start_new_thread', 'threading.Thread.start'):
            category = 'thread'
        elif event.startswith('signal.'):
            category = 'signal'
        elif event == 'open' and type(values[1]) is str and any(c in values[1] for c in 'wax+'):
            category = 'write'
        if category:
            forbidden[category] += 1
            raise RuntimeError('pure saved data only: ' + category)
    sys.dont_write_bytecode = True
    sys.addaudithook(audit)
    source_raw = (HERE / 'reader.py').read_bytes()
    spec = importlib.util.spec_from_file_location('_N07_private_saved_reader', HERE / 'reader.py')
    module = importlib.util.module_from_spec(spec)
    exec(compile(source_raw, str(HERE / 'reader.py'), 'exec', dont_inherit=True), module.__dict__)
    reader = module.Reader(args.manual)
    # Answers come directly from the sealed manual, never expected_reply or any target.
    originals = json.loads((args.manual / 'EXPECTED-W.json').read_text())['actors']
    requests = {a['id']: a['request_json'] for a in json.loads((args.manual / 'INPUTS.json').read_text())['actors']}
    positive_calls = refusals = 0
    results = []
    def wire(value):
        return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                          allow_nan=False).encode() + b'\n'
    def call(actor, request, value, *, rc=0, err=b''):
        return reader.receive(actor, sent_request=request, returncode=rc, stdout=value, stderr=err)
    def positive(row):
        nonlocal positive_calls
        value = call(row['actor'], deepcopy(requests[row['actor']]), wire(row['W']))
        if value != row['W']['result']['facts']:
            raise ValueError('complete original fact differs')
        value.clear()
        again = call(row['actor'], deepcopy(requests[row['actor']]), wire(row['W']))
        if again != row['W']['result']['facts']:
            raise ValueError('returned fact copy changed reader state')
        positive_calls += 2
    def negative(row, name, reason, *, value=None, request=None, rc=0, err=b''):
        nonlocal refusals
        positive(row)
        raw = wire(row['W']) if value is None else value
        try:
            call(row['actor'], deepcopy(requests[row['actor']]) if request is None else request,
                 raw, rc=rc, err=err)
        except module.ReaderError as error:
            if error.reason != reason:
                raise ValueError(name + ': wrong refusal ' + error.reason) from error
        else:
            raise ValueError('accepted corruption: ' + name)
        refusals += 1
        results.append(dict(actor=row['actor'], control=name, reason=reason))
        positive(row)
    def changed(row, name, reason, mutate):
        value = deepcopy(row['W']); mutate(value)
        negative(row, name, reason, value=wire(value))
    for row in originals:
        positive(row)
        raw = wire(row['W'])
        if len(raw) != 8695:
            raise ValueError('manual wire length changed')
        for label, value in [('overflow', raw[:-1] + b' ' * (16385-len(raw)) + b'\n'),
                             ('overflow-invalid-JSON', b'{' + b' ' * 16383 + b'\n')]:
            negative(row, label, 'wire-budget', value=value)
        exact = raw[:-1] + b' ' * (16384-len(raw)) + b'\n'
        if len(exact) != 16384 or call(row['actor'], requests[row['actor']], exact) != row['W']['result']['facts']:
            raise ValueError('valid complete frame at16384 was refused')
        positive_calls += 1
        for label, value, reason in [('missing-LF', raw[:-1], 'wire-framing'),
                                     ('two-LFs', raw+b'\n', 'wire-framing'),
                                     ('truncated', raw[:len(raw)//2]+b'\n', 'json-profile'),
                                     ('invalid-UTF8', b'\xff\n', 'json-profile'),
                                     ('outer-duplicate', raw.replace(b'{', b'{"status":"ok",', 1), 'json-profile'),
                                     ('JSON-float', raw.replace(b'"configured_members":43', b'"configured_members":43.0'), 'json-profile'),
                                     ('JSON-constant', raw.replace(b'"configured_members":43', b'"configured_members":NaN'), 'json-profile'),
                                     ('inner-only', wire(row['W']['result']), 'outer-shape')]:
            negative(row, label, reason, value=value)
        negative(row, 'wrong-exit', 'process-result', rc=2)
        negative(row, 'bool-exit', 'process-result', rc=False)
        negative(row, 'stderr-data', 'process-result', err=b'diagnostic')
        negative(row, 'text-stderr', 'process-result', err='')
        negative(row, 'text-stdout', 'wire-type', value=raw.decode())
        request = deepcopy(requests[row['actor']]); request['selection']['function'] = True
        negative(row, 'bool-request-ordinal', 'request-association', request=request)
        request = deepcopy(requests[row['actor']]); request['trace_authored_origins'] = True
        negative(row, 'request-trace-hook', 'request-association', request=request)
        changed(row, 'outer-extra', 'outer-shape', lambda w:w.update(extra=1))
        changed(row, 'bool-members', 'capture-identity', lambda w:w.update(configured_members=True))
        changed(row, 'old38-profile', 'capture-identity', lambda w:w.update(configured_members=38))
        changed(row, 'foreign-installation', 'capture-identity', lambda w:w.update(installation='0'*40))
        changed(row, 'mode-bool', 'runtime', lambda w:w['runtime'].update(optimize=bool(w['runtime']['optimize'])))
        changed(row, 'runtime-omission', 'runtime', lambda w:w['runtime']['flags'].pop('safe_path'))
        changed(row, 'loaded-reorder', 'loaded-members', lambda w:w['loaded_members'].reverse())
        changed(row, 'loaded-omission', 'loaded-members', lambda w:w['loaded_members'].pop())
        changed(row, 'partial-result', 'result-shape', lambda w:w['result'].pop('dependencies'))
        changed(row, 'earlier-provider-refusal', 'result-shape', lambda w:w.update(result=dict(status='provider-rejected',reason='provider-rejected',core_admission='not-run')))
        changed(row, 'public-fact-authority', 'result-authority', lambda w:w['result'].update(public_basis=True))
        changed(row, 'provider-row-order', 'dependencies', lambda w:w['result']['dependencies']['provider']['files'].reverse())
        changed(row, 'provider-missing-row', 'dependencies', lambda w:w['result']['dependencies']['provider']['files'].pop())
        changed(row, 'alias-as-row', 'dependencies', lambda w:w['result']['dependencies']['provider']['files'][1].update(canonical=w['result']['dependencies']['provider']['requested'].replace('reader.vive','selected.vive')))
        changed(row, 'extra-equal-other-provider', 'dependencies', lambda w:w['result']['dependencies']['provider']['files'].append(dict(canonical=w['result']['dependencies']['provider']['files'][1]['canonical'].replace('/A.vive','/B.vive') if '/A.vive' in w['result']['dependencies']['provider']['files'][1]['canonical'] else w['result']['dependencies']['provider']['files'][1]['canonical'].replace('/B.vive','/A.vive'),bytes=1091,blob='aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614')))
        changed(row, 'nominal-interface-hash', 'dependencies', lambda w:w['result']['dependencies']['provider'].update(interface_blob='f'*40))
        changed(row, 'wrapper-byte-count', 'dependencies', lambda w:w['result']['dependencies']['provider']['files'][0].update(bytes=1091))
        changed(row, 'query-count-bool', 'dependencies', lambda w:w['result']['dependencies']['query'].update(checked_queries=True))
        changed(row, 'query-owner', 'dependencies', lambda w:w['result']['dependencies']['query'].update(build_record_blob='0'*40))
        changed(row, 'map-omission', 'dependencies', lambda w:w['result']['dependencies']['capture']['objects'].pop())
        changed(row, 'map-worker-object', 'dependencies', lambda w:w['result']['dependencies']['capture']['objects'][-1].__setitem__(1,'0'*40))
        changed(row, 'lowered-cap', 'dependencies', lambda w:w['result']['dependencies']['limits'].update(max_bindings=31))
        changed(row, 'absolute-parse-label', 'dependencies', lambda w:w['result']['dependencies']['origins'].update(parse_source_name=w['result']['dependencies']['source']['requested']))
        changed(row, 'changed-fact', 'facts', lambda w:w['result']['facts']['domains']['Byte'].__setitem__(1,64))
        changed(row, 'fact-extra-leak', 'facts', lambda w:w['result']['facts'].update(ledger=[]))
        other = next(x for x in originals if x['actor'] != row['actor'] and x['W']['runtime']['optimize']==row['W']['runtime']['optimize'])
        negative(row, 'other-state-W', 'dependencies', value=wire(other['W']))
        # Expected data API returns are copies too; none can rewrite authority.
        reader.expected_request(row['actor']).clear(); reader.expected_reply(row['actor']).clear()
        positive(row)
    if any(forbidden.values()):
        raise ValueError('forbidden operation attempted')
    print(json.dumps(dict(status='passed-pure-N07-complete-W-reader',
        reader_blob=hashlib.sha1(b'blob '+str(len(source_raw)).encode()+b'\0'+source_raw).hexdigest(),
        actors=4, complete_original_positive_calls=positive_calls, corruption_refusals=refusals,
        exact16384_frames=4, expected_bootstrap_compact_wire_bytes_each=8695,
        forbidden=forbidden, actual_workers=0, actual_queries=0, results=results),indent=2))


if __name__ == '__main__':
    main()
