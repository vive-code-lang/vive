"""Guarded manual saved-data controls; no process, language, query or capture."""
import argparse
import base64
import builtins
from contextlib import ExitStack
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest.mock import patch

FIXTURE_BLOB = 'b5a4d41f4ce17f28466e250a03b608b57c50afc2'


def need(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def wire(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8') + b'\n'


def bind_expected(data, root):
    """Bind only the declared expected selected-artifact paths, never actual W."""
    prefix = str(root)
    for row in data['workers']:
        for key in ('artifact', 'build_record'):
            value = row['sent_request'][key]
            if value.startswith('$VIVE_ROOT/'):
                row['sent_request'][key] = prefix + value[len('$VIVE_ROOT'):]
        if row['case_id'].startswith('P-'):
            query = row['reply']['result']['dependencies']['query']
            for key in ('requested_artifact', 'requested_build_record'):
                need(query[key].startswith('$VIVE_ROOT/'), 'missing expected dependency slot')
                query[key] = prefix + query[key][len('$VIVE_ROOT'):]
    for row in data['calibrations']:
        need(row['argv'][0] == '/tmp/vive-origin-faults-20261107-01/query/calibration.elf',
             'owned calibration path changed')


def leaf_paths(value):
    pending = [((), value)]
    while pending:
        path, item = pending.pop()
        if type(item) is dict and item:
            pending.extend(((*path, key), child) for key, child in item.items())
        elif type(item) is list and item:
            pending.extend(((*path, index), child) for index, child in enumerate(item))
        else:
            yield path, item


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--fixtures', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    source = Path(__file__).resolve().with_name('reader.py')
    fixture_raw = args.fixtures.read_bytes()
    need(blob(fixture_raw) == FIXTURE_BLOB, 'independent manual data changed')
    data = json.loads(fixture_raw)
    bind_expected(data, args.root.resolve(strict=True))
    indexed = {(row['case_id'], row['mode']): row for row in data['workers']}
    guards = dict(process=0, encoder=0, language_import=0, worker_execution=0)
    real_import = builtins.__import__

    def deny(kind):
        def blocked(*unused_args, **unused_kwargs):
            guards[kind] += 1
            raise RuntimeError('forbidden saved-data operation: ' + kind)
        return blocked

    def guarded_import(name, *rest, **kwargs):
        if name == 'surface' or name.startswith('surface.'):
            return deny('language_import')(name)
        return real_import(name, *rest, **kwargs)

    def audit(event, event_args):
        if event in {'subprocess.Popen', 'os.system', 'os.posix_spawn', 'os.exec'}:
            deny('process')()
        if event == 'exec':
            name = event_args[0].co_filename
            if name != str(source) and ('/surface/' in name or name.startswith('vive-captured://')
                    or name.endswith(('/worker.py', '/profile_data.py', '/installation.py'))):
                deny('worker_execution')(name)

    accepted, refused, calibrated = [], [], []
    sys.addaudithook(audit)
    with ExitStack() as stack:
        stack.enter_context(patch.object(subprocess, 'Popen', deny('process')))
        stack.enter_context(patch.object(base64, 'b64encode', deny('encoder')))
        stack.enter_context(patch.object(builtins, '__import__', guarded_import))
        spec = importlib.util.spec_from_file_location('private_ordinary_reader', source)
        module = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = module
        spec.loader.exec_module(module)
        reader = module.Reader(args.root)

        def receive(row, *, reply=None, stdout=None, sent_request=None, rc=None, stderr=None):
            if stdout is None:
                stdout = row['stdout_exact'].encode() if 'stdout_exact' in row and reply is None else wire(row['reply'] if reply is None else reply)
            return reader.receive_worker(row['case_id'], row['mode'],
                sent_request=copy.deepcopy(row['sent_request'] if sent_request is None else sent_request),
                rc=row['rc'] if rc is None else rc, stdout=stdout,
                stderr=row['stderr'].encode() if stderr is None else stderr)

        def refuse(label, row, reason, **changes):
            try:
                receive(row, **changes)
            except module.ReaderError as error:
                need(error.reason == reason, label + ': wrong cause ' + error.reason)
            else:
                raise ValueError('accepted corrupt saved worker data: ' + label)
            refused.append(dict(case=label, reason=reason))

        for row in data['workers']:
            module.same(reader.expected_request(row['case_id']), row['sent_request'], 'manual-request')
            module.same(reader.expected_worker(row['case_id'], row['mode']), row['reply'], 'manual-worker')
            result = receive(row)
            positive = row['case_id'].startswith('P-')
            need(result.success is positive, 'wrong focused disposition')
            if positive:
                module.same(result.facts(), row['reply']['result']['facts'], 'manual-focused-facts')
                changed = result.facts(); changed['live'].append('mutation')
                module.same(result.facts(), row['reply']['result']['facts'], 'focused copy mutation')
            else:
                try:
                    result.facts()
                except module.ReaderError as error:
                    need(error.reason == 'no-facts', 'wrong refusal focus cause')
                else:
                    raise ValueError('refusal delivered focused facts')
            accepted.append(dict(case_id=row['case_id'], mode=row['mode'], wire_bytes=len(result.wire)))

        floating = indexed[('N01-float-span', 0)]
        request = reader.expected_request('N01-float-span')
        need(type(request['selection']['function_span'][0]) is float, 'intentional request float erased')
        roundtrip = module.request_json(wire(request))
        need(type(roundtrip['selection']['function_span'][0]) is float
             and roundtrip['selection']['function_span'][0] == 11.0, 'request float roundtrip')
        changed = copy.deepcopy(request); changed['selection']['function_span'][0] = 11
        refuse('normalized-request-float', floating, 'request-association', sent_request=changed)
        changed = copy.deepcopy(reader.expected_request('N01-Boolean-function')); changed['selection']['function'] = 1
        refuse('normalized-request-Boolean', indexed[('N01-Boolean-function', 0)], 'request-association', sent_request=changed)
        changed = copy.deepcopy(reader.expected_request('N01-extra-trace')); del changed['trace_authored_origins']
        refuse('stripped-malformed-key', indexed[('N01-extra-trace', 0)], 'request-association', sent_request=changed)
        changed = copy.deepcopy(floating['reply']); changed['configured_members'] = 43.0
        refuse('float-response', floating, 'json-profile', reply=changed)
        changed = copy.deepcopy(floating['reply']); changed['loaded_members'] = reader.expected_worker('P-owner-1', 0)['loaded_members']
        refuse('early-refusal-with-late-loaded-set', floating, 'worker-envelope', reply=changed)
        row = indexed[('N02-unused-S_NAME', 0)]
        for field, value in [('code', 'S_SCOPE'), ('message', 'wrong'), ('line', 19), ('column', 44), ('source', 'unused-name.vive')]:
            changed = copy.deepcopy(row['reply']); changed['result']['diagnostic'][field] = value
            refuse('diagnostic-' + field, row, 'worker-envelope', reply=changed)
        row = indexed[('N03-Bool-profile', 0)]
        changed = copy.deepcopy(row['reply']); changed['result'] = copy.deepcopy(indexed[('N02-unused-S_NAME', 0)]['reply']['result'])
        refuse('Source-error-instead-of-admitted-profile', row, 'worker-envelope', reply=changed)
        row = indexed[('N08-real-Core65', 0)]
        changed = copy.deepcopy(row['reply']); changed['result'] = dict(status='unavailable', reason='query-exit', core_admission='not-run')
        refuse('wrong-provider-exit-cause', row, 'worker-envelope', reply=changed)
        row = indexed[('N11-owner-bindings-0', 0)]
        changed = copy.deepcopy(row['reply']); changed['result']['reason'] = 'limit-schema'
        refuse('schema-instead-of-collector-budget', row, 'worker-envelope', reply=changed)
        changed = copy.deepcopy(row['reply']); changed['result']['facts'] = {}
        refuse('partial-refusal-facts', row, 'worker-envelope', reply=changed)

        row = indexed[('P-shadow-2', 0)]
        for component in row['reply']['result']['dependencies']:
            changed = copy.deepcopy(row['reply']); del changed['result']['dependencies'][component]
            refuse('positive-descriptor-remove-' + component, row, 'worker-envelope', reply=changed)
        for path, value in leaf_paths(row['reply']['result']['dependencies']):
            changed = copy.deepcopy(row['reply']); parent = changed['result']['dependencies']
            for key in path[:-1]: parent = parent[key]
            parent[path[-1]] = not value if type(value) is bool else value + 1 if type(value) is int else str(value) + '!'
            refuse('positive-descriptor-leaf-' + '.'.join(map(str, path)), row, 'worker-envelope', reply=changed)
        changed = copy.deepcopy(row['reply']); changed['result']['facts']['live'][0] = changed['result']['facts']['name_resolution']['h']
        refuse('positive-shadow-owner-swap', row, 'worker-envelope', reply=changed)
        changed = copy.deepcopy(row['reply']); changed['runtime']['flags']['utf8_mode'] = 1
        refuse('runtime-complete-flag', row, 'worker-envelope', reply=changed)
        changed = copy.deepcopy(row['reply']); changed['loaded_members'].pop()
        refuse('positive-loaded-subset', row, 'worker-envelope', reply=changed)
        raw = wire(row['reply'])
        receive(row, stdout=raw[:-1] + b' ' * (16384 - len(raw)) + b'\n')
        oversized_request = copy.deepcopy(floating['sent_request'])
        oversized_request['selection']['function_span'][0] = 11
        refuse('whole-W-first', floating, 'wire-budget', stdout=b' ' * 16385, sent_request=oversized_request)
        refuse('missing-LF', row, 'wire-framing', stdout=raw[:-1])
        refuse('second-LF', row, 'wire-framing', stdout=raw + b'\n')
        refuse('Boolean-exit', row, 'process-exit', rc=False)
        refuse('duplicate-response-key', row, 'json-profile', stdout=b'{"status":"ok",' + raw[1:])
        budget = indexed[('N12-long-full-W', 0)]
        refuse('compact-budget-rescue', budget, 'budget-frame', stdout=wire(budget['reply']))
        refuse('budget-wrong-exit', budget, 'process-exit', rc=0)
        refuse('budget-stderr', budget, 'process-stderr', stderr=b'noise')
        full = copy.deepcopy(indexed[('P-short-0', 0)]['reply'])
        source_name = budget['sent_request']['source']; source_row = full['result']['dependencies']['source']
        source_row['requested'] = source_row['canonical_entry'] = source_name
        source_row['files'][0]['logical'] = source_row['files'][0]['canonical'] = source_name
        full['result']['dependencies']['anchor'] = str(Path(source_name).parent)
        refuse('long-full-success-never-focused', budget, 'wire-budget', stdout=wire(full), rc=0)

        def calibrate(row, **changes):
            values = dict(argv=row['argv'], cwd=row['cwd'], environment=row['environment'], rc=row['rc'],
                stdout=wire(row['stdout_json']) if 'stdout_json' in row else row['stdout_exact'].encode(),
                stderr=row['stderr'].encode())
            values.update(changes)
            return reader.receive_calibration(row['id'], **values)

        def bad_cal(label, row, reason, **changes):
            try:
                calibrate(row, **changes)
            except module.ReaderError as error:
                need(error.reason == reason, label + ': wrong calibration cause')
            else:
                raise ValueError('accepted corrupt calibration data: ' + label)
            refused.append(dict(case=label, reason=reason))

        for row in data['calibrations']:
            calibrate(row); calibrated.append(row['id'])
        good, bad = data['calibrations']
        changed = copy.deepcopy(good['stdout_json']); changed['interface']['nominals'][0]['constructible'] = True
        bad_cal('calibration-complete-interface', good, 'calibration-snapshot', stdout=wire(changed))
        changed = copy.deepcopy(good['stdout_json']); changed['sources'][0][1] += '\n'
        bad_cal('calibration-complete-closure', good, 'calibration-snapshot', stdout=wire(changed))
        bad_cal('calibration-wrong-env', good, 'calibration-invocation', environment=dict(LC_ALL='C.UTF-8', TZ='UTC'))
        bad_cal('calibration-not-Core65', bad, 'calibration-exit', rc=1)
        bad_cal('calibration-lost-diagnostic', bad, 'calibration-stderr', stderr=b'')
        bad_cal('calibration-old-loader-prefix', bad, 'calibration-stderr',
                stderr=b'/tmp/vive-origin-faults-20261107-01/providers/bad.vive: line 1: expected an import, type, record, resource, procedure, method, binding, table or map declaration\n')
        bad_cal('calibration-suffix-only', bad, 'calibration-stderr',
                stderr=b'expected an import, type, record, resource, procedure, method, binding, table or map declaration\n')
        bad_cal('calibration-extra-output', bad, 'calibration-stdout', stdout=b'extra')
        archived = copy.deepcopy(good['argv'])
        archived[0] = str(args.root.resolve()) + '/docs/research/results/surface-custody-context/sealed-query/normal/inputs/declarations.elf'
        bad_cal('calibration-archived-argv0', good, 'calibration-invocation', argv=archived)
        alternate = copy.deepcopy(good['argv']); alternate[0] += '.alternate'
        bad_cal('calibration-alternate-argv0', good, 'calibration-invocation', argv=alternate)
        with patch.object(Path, 'read_bytes', lambda *unused: (_ for _ in ()).throw(ValueError('delegation performed IO'))):
            old = reader.old_corpus_spec()
        need(old['receiver']['blob'] == 'ca5c698d1faa53d4b18c6da1042201a0eb9e4ad1'
             and old['corpus']['old_case_root'] == '/tmp/vive-origins-20261107-01'
             and old['N13']['per_mode']['total'] == 156, 'old data delegation changed')

        portable = 0
        with tempfile.TemporaryDirectory(prefix='ordinary-reader-data-') as temporary:
            alternate = Path(temporary)
            paths = [module.ORDINARY + 'selection.json', module.ORDINARY + 'FREEZE.json',
                     module.ORDINARY + 'calibration-transport.json', module.ORDINARY + 'calibration-diagnostic.json']
            paths += [module.HERE + name for name in module.BASE_OBJECTS]
            freeze = json.loads((args.root / module.ORDINARY / 'FREEZE.json').read_bytes())
            paths += [module.ORDINARY + row['path'] for row in freeze['files']]
            for relative in paths:
                target = alternate / relative; target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes((args.root / relative).read_bytes())
            other = module.Reader(alternate); local = json.loads(fixture_raw); bind_expected(local, alternate)
            for row in local['workers']:
                stdout = row['stdout_exact'].encode() if 'stdout_exact' in row else wire(row['reply'])
                other.receive_worker(row['case_id'], row['mode'], sent_request=row['sent_request'],
                                     rc=row['rc'], stdout=stdout, stderr=b'')
                portable += 1
            for row in local['calibrations']:
                other.receive_calibration(row['id'], argv=row['argv'], cwd=row['cwd'], environment=row['environment'],
                    rc=row['rc'], stdout=wire(row['stdout_json']) if 'stdout_json' in row else row['stdout_exact'].encode(),
                    stderr=row['stderr'].encode())
            portable_calibrations = len(local['calibrations'])
    need(not any(guards.values()), 'forbidden operation attempted')
    need(not any(name == 'surface' or name.startswith('surface.') for name in sys.modules), 'language module imported')
    report = dict(status='pure-ordinary-reader-pass', optimization=sys.flags.optimize,
        reader_blob=blob(source.read_bytes()), fixture_blob=FIXTURE_BLOB,
        manual_worker_envelopes=accepted, manual_direct_calibrations=calibrated,
        alternate_metadata_root_envelopes=portable, precise_saved_data_refusals=refused,
        alternate_metadata_root_calibrations=portable_calibrations,
        request_float_preserved=True, response_integer_profile=True, old_corpus_delegation='data only; no IO',
        guards=guards, actual_processes_queries_encodings_probes_languages_targets=0,
        limits='Manual data only; no real stage/Core65/frame success, old N05/N13 execution or thirteen-group qualification')
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print('PASS: 40 worker envelopes, 2 calibration fixtures, float separation, ' + str(len(refused)) + ' corruptions; guards zero')


if __name__ == '__main__':
    main()
