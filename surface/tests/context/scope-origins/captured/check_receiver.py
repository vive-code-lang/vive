"""Manual saved-data receiver checks; no worker, probe, encoder or language run."""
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

FIXTURE_BLOB = 'dadedebdce6799cb848fc467f85593a8602bbfe6'


def need(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def wire(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8') + b'\n'


def bind_fixture_paths(fixtures, root_name):
    # Only these expected selected query/owner fields bind to this checkout.
    # Facts, source/case-root slots and actual wire bytes are never normalized.
    for row in fixtures:
        for parent, key in ((row['sent_request'], 'artifact'), (row['sent_request'], 'build_record'),
                            (row['reply']['result']['dependencies']['query'], 'requested_artifact'),
                            (row['reply']['result']['dependencies']['query'], 'requested_build_record')):
            value = parent[key]
            need(type(value) is str and value.startswith('$VIVE_ROOT/'), 'undeclared fixture path substitution')
            parent[key] = root_name + value[len('$VIVE_ROOT'):]


def leaves(value):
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
    parser.add_argument('--fixtures', type=Path, required=True,
                        help='independent assemble_manual.py output; exact frozen blob required')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    receiver_path = here / 'receiver.py'
    fixture_raw = args.fixtures.read_bytes()
    need(blob(fixture_raw) == FIXTURE_BLOB, 'manual fixture changed')
    fixtures = json.loads(fixture_raw)['cases']
    bind_fixture_paths(fixtures, str(args.root.resolve(strict=True)))
    indexed = {(row['case_id'], row['mode']): row for row in fixtures}
    observed = dict(popen=0, encoder=0, language_import=0, worker_execution=0)
    real_import = builtins.__import__

    def deny(kind):
        def blocked(*unused_args, **unused_kwargs):
            observed[kind] += 1
            raise RuntimeError('forbidden test operation: ' + kind)
        return blocked

    def import_guard(name, *rest, **kwargs):
        if name == 'surface' or name.startswith('surface.'):
            return deny('language_import')(name)
        return real_import(name, *rest, **kwargs)

    def audit(event, event_args):
        if event in {'subprocess.Popen', 'os.system', 'os.posix_spawn', 'os.exec'}:
            deny('popen')()
        if event == 'exec':
            filename = event_args[0].co_filename
            if filename != str(receiver_path) and (
                    '/surface/' in filename or filename.startswith('vive-captured://')
                    or filename.endswith(('/worker.py', '/profile_data.py', '/installation.py'))):
                deny('worker_execution')(filename)

    positives, refusals = [], []
    sys.addaudithook(audit)
    with ExitStack() as stack:
        stack.enter_context(patch.object(subprocess, 'Popen', deny('popen')))
        stack.enter_context(patch.object(base64, 'b64encode', deny('encoder')))
        stack.enter_context(patch.object(builtins, '__import__', import_guard))
        spec = importlib.util.spec_from_file_location('private_scoped_origin_receiver', receiver_path)
        module = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = module
        spec.loader.exec_module(module)
        receiver = module.Receiver(args.root)

        def receive(row, *, reply=None, stdout=None, sent_request=None, returncode=0, stderr=b''):
            return receiver.receive_success(row['case_id'], row['mode'],
                sent_request=copy.deepcopy(row['sent_request'] if sent_request is None else sent_request),
                returncode=returncode, stdout=wire(row['reply'] if reply is None else reply) if stdout is None else stdout,
                stderr=stderr)

        def refuse(label, row, reason, **changes):
            try:
                receive(row, **changes)
            except module.ReceiverError as error:
                allowed = reason if type(reason) is tuple else (reason,)
                need(error.reason in allowed, label + ': wrong refusal ' + error.reason)
                actual_reason = error.reason
            else:
                raise ValueError('receiver accepted ' + label)
            refusals.append(dict(case=label, reason=actual_reason))

        for row in fixtures:
            need(receiver.expected_request(row['case_id']) == row['sent_request'], 'independent request projection')
            module.same(receiver.expected_reply(row['case_id'], row['mode']), row['reply'], 'independent envelope projection')
            observation = receive(row)
            module.same(observation.facts(), row['reply']['result']['facts'], 'focused facts differ')
            need(observation.wire == wire(row['reply']) and observation.source_blob ==
                 row['reply']['result']['dependencies']['source']['files'][0]['blob'], 'full W/edition not retained')
            altered = observation.facts()
            altered['live'].append('caller change')
            module.same(observation.facts(), row['reply']['result']['facts'], 'focused copy rewrote saved W')
            positives.append(dict(case_id=row['case_id'], mode=row['mode'], wire_bytes=len(observation.wire)))

        for mode in (0, 1):
            before, after = indexed[('before/worker/2', mode)], indexed[('after/worker/2', mode)]
            module.same(before['sent_request'], after['sent_request'], 'pair request must intentionally match')
            module.same(before['reply']['result']['facts'], after['reply']['result']['facts'], 'pair fact must intentionally match')
            refuse('old-before-W-as-after-mode' + str(mode), after, 'dependencies', stdout=wire(before['reply']))

        row = indexed[('shadow/run/5', 0)]
        damaged = copy.deepcopy(row['reply'])
        damaged['result']['facts']['live'][0] = copy.deepcopy(damaged['result']['facts']['name_resolution']['h'])
        refuse('owner-shadow-binding-swap', row, 'facts', reply=damaged)
        for key, value in [('boundary', 'changed'), ('loop', {}), ('core_admission', True)]:
            damaged = copy.deepcopy(row['reply']); damaged['result']['facts'][key] = value
            refuse('fact-' + key, row, 'facts', reply=damaged)
        for field in ('filesystem_encoding', 'import_paths'):
            damaged = copy.deepcopy(row['reply']); del damaged['runtime'][field]
            refuse('runtime-remove-' + field, row, 'runtime', reply=damaged)
        for field, value in [('utf8_mode', 1), ('safe_path', 1)]:
            damaged = copy.deepcopy(row['reply']); damaged['runtime']['flags'][field] = value
            refuse('runtime-flag-' + field, row, 'runtime', reply=damaged)
        for kind in ('remove', 'duplicate', 'reorder'):
            damaged = copy.deepcopy(row['reply']); loaded = damaged['loaded_members']
            if kind == 'remove': loaded.pop()
            elif kind == 'duplicate': loaded[-1] = loaded[0]
            else: loaded[0], loaded[1] = loaded[1], loaded[0]
            refuse('loaded-' + kind, row, 'loaded-members', reply=damaged)
        damaged = copy.deepcopy(row['reply']); damaged['configured_members'] = True
        refuse('Boolean-configured-count', row, 'capture-identity', reply=damaged)
        damaged = copy.deepcopy(row['reply']); damaged['result']['public_basis'] = 0
        refuse('integer-public-basis', row, 'result-authority', reply=damaged)
        request = copy.deepcopy(row['sent_request']); request['selection']['statement'] += 1
        refuse('wrong-sent-selection', row, 'request-association', sent_request=request)
        request = copy.deepcopy(row['sent_request']); request['source'] += '.alias'
        refuse('wrong-sent-source-alias', row, 'request-association', sent_request=request)
        for component in row['reply']['result']['dependencies']:
            damaged = copy.deepcopy(row['reply']); del damaged['result']['dependencies'][component]
            refuse('descriptor-remove-' + component, row, 'dependencies', reply=damaged)
        for path, value in leaves(row['reply']['result']['dependencies']):
            damaged = copy.deepcopy(row['reply']); parent = damaged['result']['dependencies']
            for part in path[:-1]: parent = parent[part]
            parent[path[-1]] = not value if type(value) is bool else value + 1 if type(value) is int else str(value) + '!'
            refuse('descriptor-leaf-' + '.'.join(map(str, path)), row, 'dependencies', reply=damaged)

        raw = wire(row['reply'])
        receive(row, stdout=raw[:-1] + b' ' * (16384 - len(raw)) + b'\n')
        refuse('whole-W-16385-bytes', row, 'wire-budget', stdout=raw[:-1] + b' ' * (16385 - len(raw)) + b'\n')
        refuse('missing-final-LF', row, 'wire-framing', stdout=raw[:-1])
        refuse('two-LF', row, 'wire-framing', stdout=raw + b'\n')
        refuse('nonempty-stderr', row, 'process-result', stderr=b'noise')
        refuse('Boolean-exit-code', row, 'process-result', returncode=False)
        refuse('duplicate-key', row, 'json-profile', stdout=b'{"status":"ok",' + raw[1:])
        damaged = copy.deepcopy(row['reply']); damaged['configured_members'] = 43.0
        refuse('floating-count', row, 'json-profile', reply=damaged)
        # Different host JSON parsers can refuse depth or decode the array. Both
        # paths must be a controlled ReceiverError, never a host RecursionError.
        refuse('deep-untrusted-JSON', row, ('json-profile', 'outer-shape'),
               stdout=b'[' * 2000 + b'0' + b']' * 2000 + b'\n')
        # A second data-only root proves the fixture does not retain this
        # checkout's home path. Copy only the eight pinned metadata files.
        portable_count = 0
        with tempfile.TemporaryDirectory(prefix='scoped-origin-receiver-portable-') as temporary:
            portable_root = Path(temporary)
            destination = portable_root / module.HERE
            destination.mkdir(parents=True)
            for name in (*module.PACKET_OBJECTS, 'approval.json', 'runtime-selection.json'):
                (destination / name).write_bytes((args.root / module.HERE / name).read_bytes())
            portable = module.Receiver(portable_root)
            portable_rows = json.loads(fixture_raw)['cases']
            bind_fixture_paths(portable_rows, str(portable_root))
            for item in portable_rows:
                result = portable.receive_success(item['case_id'], item['mode'],
                    sent_request=item['sent_request'], returncode=0, stdout=wire(item['reply']), stderr=b'')
                module.same(result.facts(), item['reply']['result']['facts'], 'portable literal facts')
                portable_count += 1
    need(not any(observed.values()), 'forbidden operation attempted')
    need(not any(name == 'surface' or name.startswith('surface.') for name in sys.modules), 'language import occurred')
    report = dict(status='pure-saved-data-receiver-pass', optimization=sys.flags.optimize,
        receiver_blob=blob(receiver_path.read_bytes()), manual_fixture_blob=FIXTURE_BLOB,
        positive_saved_replies=positives, positive_full_wire_boundary=16384,
        alternate_metadata_root_saved_replies=portable_count,
        precise_saved_data_refusals=refusals, guards=observed,
        actual_workers_queries_encodings_probes_builds_source_core_runtime_model_tests=0,
        queued_causal_groups=13,
        limits='Manual saved-data comparison only; no real producer, process controller or frozen causal group qualified')
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print('PASS: 16 manual saved replies, full-W boundary, ' + str(len(refusals)) + ' precise corruptions; guards zero')


if __name__ == '__main__':
    main()
