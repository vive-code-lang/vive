# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""UNRUN independent in-memory G01–G08 controls; Root reviews before execution."""
import argparse
from contextlib import ExitStack, redirect_stderr
from copy import deepcopy
import hashlib
import io
import json
from pathlib import Path
import stat
import sys
from types import ModuleType, SimpleNamespace as NS
from unittest.mock import patch

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
TASK = HERE
# Author's sealed unbound controller edition. Root must review this harness
# before execution and explicitly rebind if its promoted controller differs.
# The offered source path never supplies its own accepted hash.
CONTROLLER = (28553, '4cd28141345f63f4ecb2f8c7cffd482697b866dc')
DATA = (42155, '2b56f4ff1077376f071a497ec2465202eb522827')
CONTROLS = (3885, 'a23983dd3110798a82f869c54b64e3baba237b6f')
IDS = ('J01-healthy', 'J02-unused', 'J03-provider-drift', 'J04-source-drift')
DENIED = dict(process=0, source=0, network=0, filesystem=0, signal=0)


def need(value, message):
    if not value:
        raise AssertionError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=False, allow_nan=False).encode()


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def owned(path, known):
    raw = path.read_bytes()
    need((len(raw), blob(raw)) == known, 'selected source/data differs: '+str(path))
    return raw


def audit(event, args):
    category = None
    if event.startswith(('subprocess.', 'os.exec', 'os.spawn', 'os.fork', '_thread.')):
        category = 'process'
    elif event == 'import' and args[0].split('.')[0] in ('surface', 'ctypes'):
        category = 'source'
    elif event.startswith('socket.'):
        category = 'network'
    elif event.startswith(('os.kill', 'os.posix_spawn')):
        category = 'signal'
    elif event == 'open' or event in ('os.mkdir', 'os.rename', 'os.remove', 'os.rmdir', 'os.chmod'):
        category = 'filesystem'
    if category:
        DENIED[category] += 1
        raise AssertionError('real effect forbidden: '+event)


def blocked(category):
    def reject(*args, **kwargs):
        DENIED[category] += 1
        raise AssertionError('real '+category+' call forbidden')
    return reject


def wire(data, case):
    """Independent frozen equations; never call the controller's expected_wire."""
    dependencies = deepcopy(data['worker_dependency_base'])
    dependencies.update(deepcopy(case['worker_dependency_values']))
    result = deepcopy(data['worker_result_base'])
    result['facts'], result['dependencies'] = deepcopy(data['exact_facts']), dependencies
    frame = canonical(dict(deepcopy(data['worker_header']), result=result))+b'\n'
    expected = case['worker_stdout_framing']
    need((len(frame), blob(frame), hashlib.sha256(frame).hexdigest()) ==
         (expected['bytes'], expected['blob'], expected['sha256']), 'manual full W assembly')
    return frame


class SnapshotUnavailable(ValueError):
    def __init__(self, reason):
        self.reason = reason
        super().__init__(reason)


class EditError(ValueError):
    def __init__(self, code, message):
        self.code = code
        super().__init__(message)


class PartialTimeout(TimeoutError):
    def __init__(self):
        self.stdout, self.stderr = b'partial\x00stdout', b'partial\xffstderr'
        super().__init__('selected fake timeout')


class Model:
    """Fake target interactions, using actual controller wrappers and classifier."""
    def __init__(self, module, data, fault=None):
        self.m, self.data, self.fault = module, deepcopy(data), fault
        self.events, self.receipts, self.saved, self.writes = [], {}, [], []
        self.e = module.Effects('a'*40)
        self.e.data = deepcopy(data)
        self.e.error_during_effect = None
        self.e.old = dict(installation=dict(directory='/fake/installation'),
                          interpreter=dict(invocation='/fake/python'))
        self.e.bound = self.e.output_owned = True
        self.e.keep, self.e.save, self.e.guard = self.keep, self.save, self.guard
        self.e.append_lf = self.write
        self.e.snapshot_module, self.e.edit = NS(SnapshotUnavailable=SnapshotUnavailable), NS(EditError=EditError)
        self.e.authored = NS(index_scope_origins=lambda: None)
        self.e.facts_module = NS(collect_entry=lambda: None)
        self.e.join = NS(custody_selection=NS(parse_selection=lambda raw: json.loads(raw)),
                         WorkerSelection=lambda *args: NS(values=args),
                         custody_dependencies=NS(observe_objects=lambda _: ('fake-owned-objects',)),
                         inspect_owned=self.join)
        self.e.runner = NS(prepare_request=self.prepare, run_worker=self.worker,
                           FIXED_LAUNCHER='inert fake launcher; never executed')
        self.e.sealed = NS(SealedQuery=NS(capture=lambda *args, **kwargs: self.query()))

    def keep(self, name, raw):
        need(type(raw) is bytes, 'retained channels must be bytes')
        if self.fault == 'partial-receipt' and name.endswith('-worker-stderr.bin'):
            raise OSError('selected fake receipt failure')
        self.receipts[name] = bytes(raw)
        return dict(path='/fake/receipts/'+name, bytes=len(raw), blob=blob(raw), identity=[1, len(self.receipts)])

    def save(self):
        self.saved.append(deepcopy(self.e.report))
        if self.fault == 'partial-receipt' and self.e.report['first_failure'] is not None:
            raise OSError('selected fake final save failure')

    def guard(self, label):
        self.events.append(('guard', label))
        if self.fault == 'partial-receipt' and label in ('final', 'finally'):
            raise OSError('selected fake '+label+' guard failure')
        self.e.report['guards'].append(label)

    def query(self):
        model = self
        class Query:
            def _execute(self):
                case = model.e.current
                index = len(model.e.active['host'])
                ref = case['query_calls'][index]['provider_text']
                return canonical(dict(version=1, entry=case['provider'],
                    sources=[[case['provider'], model.data['inputs'][ref]['utf8']]],
                    interface=model.data['host_expected_interface'])), b'', 0
            def close(self):
                model.events.append(('close', model.e.current['id']))
        return Query()

    def prepare(self, *args, **kwargs):
        request = canonical(self.e.current['request'])
        return NS(request_bytes=request, stdin=b'owned-fake-stdin\n')

    def worker(self, prepared, **kwargs):
        case = self.e.current
        self.events.append(('worker', case['id']))
        need(prepared.request_bytes == canonical(case['request']) and
             prepared.request_bytes+b'\n' != prepared.request_bytes, 'unframed request carrier')
        if self.fault == 'partial-receipt':
            raise PartialTimeout()
        result = NS(returncode=0, stdout=wire(self.data, case), stderr=b'',
                    args=['/fake/python', '-I', '-S', '-B', '-c', self.e.runner.FIXED_LAUNCHER])
        if self.fault == 'rc': result.returncode = 2
        if self.fault == 'stderr': result.stderr = b'exact\xffstderr\r\n'
        if self.fault == 'wire': result.stdout = result.stdout[:-2]+b'!\n'
        return result

    def write(self, case):
        need(self.e.active['admitted'] == 1 and
             case['id']+'-worker-stdout.bin' in self.receipts, 'write before complete raw admission')
        if self.fault == 'write': raise OSError('selected fake write failure')
        self.writes.append(case['intervention']['path'])
        if self.fault == 'post-receipt': raise OSError('selected fake post-write receipt failure')
        self.e.active['write_complete'] = True
        self.e.report['planned_writes'] += 1

    def join(self, *args, **kwargs):
        case, query = self.e.current, kwargs['query']
        self.events.append(('join', case['id']))
        query._execute()
        if case['id'] == 'J02-unused':
            forbidden = {'objects': lambda: self.e.join.custody_dependencies.observe_objects(None),
                         'origins': lambda: self.e.authored.index_scope_origins(),
                         'prepares': lambda: self.e.runner.prepare_request(),
                         'workers': lambda: self.e.runner.run_worker(None)}
            if self.fault in forbidden: forbidden[self.fault]()
            query._execute()
            return NS(legacyreply=deepcopy(case['expected']['legacy_fields']),
                      facts={} if self.fault == 'facts' else None,
                      request=None, worker_result=None, dependencies=None)
        self.e.join.custody_dependencies.observe_objects(None)
        prepared = self.e.runner.prepare_request()
        result = self.e.runner.run_worker(prepared, interpreter='/fake/python',
                    cwd=str(Path(case['source']).parent), optimize=0)
        query._execute()
        if case['id'] == 'J03-provider-drift': raise SnapshotUnavailable('provider-changed')
        if case['id'] == 'J04-source-drift': raise EditError('E_STALE', 'Surface source changed during inspection')
        return NS(legacyreply=deepcopy(case['expected']['legacy_fields']), facts=deepcopy(self.data['exact_facts']),
                  request=deepcopy(case['request']), worker_result=result,
                  dependencies=NS(value=json.loads(wire(self.data, case))['result']['dependencies']))

    def call(self, case):
        # Only the Core build-record file effect is replaced here; all source,
        # provider, query and worker operations above are fake owned values.
        with patch.object(self.m, 'read_file', return_value=({}, b'fake build record')):
            return self.m.run_case(case, self.e)


def refused(action, message=None):
    try:
        action()
    except ValueError as error:
        if message is not None: need(message in str(error), 'wrong controlled refusal: '+str(error))
        return error
    raise AssertionError('expected controlled ValueError')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--controller', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    need(CONTROLLER is not None, 'reviewed controller source selection is unbound')
    need(args.output.is_absolute() and not args.output.exists() and not args.output.is_symlink(),
         'fresh exclusive output required')
    raw = owned(args.controller, tuple(CONTROLLER))
    data = json.loads(owned(TASK/'DATA.json', DATA))
    controls = json.loads(owned(TASK/'ROOT-CONTROLS.json', CONTROLS))
    need([c['id'] for c in data['records']] == list(IDS) and
         [g['id'] for g in controls['groups']] == ['G%02d'%n for n in range(1, 9)], 'frozen case order')
    expected_wires = {case['id']: wire(data, case) for case in data['records'] if case['predicted_workers']}
    report = dict(schema='owned-join-independent-fake-controls/1', source=dict(bytes=len(raw), blob=blob(raw)),
                  optimize=sys.flags.optimize, groups=[], successful_controls=0, refusal_controls=0,
                  first_failure=None, guarded_effects=DENIED, actual_target_calls=0,
                  limits='In-memory controller logic only; no actual Source, query, worker, Git, filesystem ownership or process qualification.')
    m = ModuleType('owned_join_controller_under_test')
    # All imports made by the controller are stdlib; preload them before closing
    # filesystem access. No controller __main__ branch runs during this exec.
    import builtins, importlib, os, re, signal, subprocess, unittest.mock
    code = compile(raw, str(args.controller), 'exec')
    m.__file__ = str(args.controller)
    # This is the checker's only owned output, opened exclusively before the
    # no-filesystem target guard. No controller output/case directory is created.
    receipt = args.output.open('xb')
    rows = []
    def record(group, label, kind, action):
        action()
        rows.append(dict(group=group, label=label, kind=kind, status='passed'))
    def model(fault=None): return Model(m, data, fault)
    def stopped(fault, case, reason):
        sim = model(fault)
        need(not sim.call(case), 'bad case accepted')
        need(reason in sim.e.report['first_failure']['reason'], 'first refusal correspondence')
        need(sim.e.report['expected_drift_exceptions'] == 0 and not sim.writes, 'bad frame/write classified drift')
        need([v for k, v in sim.events if k == 'join'] == [case['id']], 'unexpected later case')
        return sim
    first, unused, provider, source = data['records']
    try:
        # Audit installs only for this standalone execution, never on import.
        sys.addaudithook(audit)
        exec(code, m.__dict__)
        with ExitStack() as stack:
            for name in ('Popen', 'run', 'call', 'check_call', 'check_output'):
                stack.enter_context(patch.object(subprocess, name, side_effect=blocked('process')))
            stack.enter_context(patch.object(signal, 'signal', side_effect=blocked('signal')))

            for output_exists in (True, False):
                def existing(output_exists=output_exists):
                    e = m.Effects('a'*40)
                    fake_output, fake_cases = NS(exists=lambda: output_exists, is_symlink=lambda: False), NS(exists=lambda: not output_exists, is_symlink=lambda: False)
                    sentinel = dict(raw=b'original\x00report', mode=0o640, identity=[3,4,5,6])
                    original = deepcopy(sentinel)
                    with patch.object(m, 'OUTPUT', fake_output), patch.object(m, 'CASES', fake_cases), \
                         patch.object(m, 'Effects', return_value=e), \
                         patch.object(e, 'save', side_effect=lambda:sentinel.update(raw=b'overwritten')) as save, \
                         patch.object(e, 'guard') as guard, patch.object(e, 'load_targets') as load, patch.object(e, 'stage') as stage, \
                         patch.object(sys, 'argv', ['check.py','--source-revision','a'*40]), redirect_stderr(io.StringIO()):
                        rc = m.main()
                    need(rc == 1 and 'already exists' in e.report['first_failure']['reason'], 'preexisting root first cause')
                    need(not e.output_owned and not e.bound and not e.report['cases'] and sentinel == original and
                         all(not op.called for op in (save,guard,load,stage)), 'preexisting root writes/target setup')
                record('G01', 'existing-output' if output_exists else 'existing-case', 'refusal', existing)

            def early_failure(kind):
                e = m.Effects('a'*40)
                absent = NS(exists=lambda: False, is_symlink=lambda: False)
                old = dict(git_tool=dict(path='/fake/git', bytes=3, blob='b'*40, identity=[1]))
                def protect(*args, **kwargs):
                    if kind == 'input': raise ValueError('selected input identity differs')
                    return canonical(old)
                class Paths:
                    def __call__(self, value): return value
                    def cwd(self): return m.ROOT
                with ExitStack() as s:
                    s.enter_context(patch.object(m, 'OUTPUT', absent)); s.enter_context(patch.object(m, 'CASES', absent))
                    s.enter_context(patch.object(m, 'ROOT_SELECTION', None))
                    if kind != 'unbound':
                        # Preflight's selected startup attributes are simulated;
                        # this does not initialize signals or probe a real host.
                        class Output:
                            def exists(self): return False
                            def is_symlink(self): return False
                            def __truediv__(self, name): return '/fake/'+name
                        s.enter_context(patch.object(m, 'OUTPUT', Output()))
                        s.enter_context(patch.object(m, 'ROOT_SELECTION', {}))
                        s.enter_context(patch.object(m, 'Path', Paths()))
                        s.enter_context(patch.object(sys, 'pycache_prefix', '/fake/pycache'))
                        s.enter_context(patch.object(e, 'protect', side_effect=protect))
                        s.enter_context(patch.object(m, 'read_file', return_value=({'identity':[1]}, None)))
                        s.enter_context(patch.object(m.signal, 'signal', return_value=None))
                        s.enter_context(patch.object(e, 'git', return_value=b'wrong-head\n'))
                    error = refused(e.preflight, {'unbound':'unbound', 'input':'selected input', 'head':'HEAD differs'}[kind])
                e.fail(error)
                need(e.report['first_failure'] == dict(type='ValueError', reason=str(error)), 'preflight first cause')
                need(not e.bound and not e.report['cases'], 'preflight reached targets')
            for kind in ('unbound', 'input', 'head'):
                record('G02', kind, 'refusal', lambda kind=kind: early_failure(kind))

            def sequence():
                sim = model()
                for case in data['records']: need(sim.call(case), 'four-case sequence refused')
                keys = ('join_calls', 'host_snapshots', 'workers_completed', 'complete_worker_frames_admitted',
                        'planned_writes', 'returned_join_successes', 'returned_source_failures', 'expected_drift_exceptions')
                need([sim.e.report[k] for k in keys] == [4, 8, 3, 3, 2, 1, 1, 2], 'manual G03 counts')
                need([v for k,v in sim.events if k == 'join'] == list(IDS), 'sequence order')
                need(sim.e.report['independent_worker_inner_count'] is None and sim.e.report['worker_reported_observations'] == 6, 'telemetry distinction')
                for case in (first, provider, source):
                    framed = sim.receipts[case['id']+'-request.json']
                    need(framed == canonical(case['request'])+b'\n', 'retained request framing')
            record('G03', 'four-case-manual-counts', 'success', sequence)
            record('G04', 'adjacent-whole-W', 'success', lambda: need(model().call(first), 'adjacent healthy'))
            for fault in ('rc', 'stderr', 'wire'):
                def bad(fault=fault):
                    sim = stopped(fault, provider, 'complete worker frame differs')
                    need(provider['id']+'-worker-stdout.bin' in sim.receipts and provider['id']+'-worker-stderr.bin' in sim.receipts, 'raw channels missing')
                    expected = expected_wires[provider['id']]
                    need(sim.receipts[provider['id']+'-worker-stdout.bin'] == (expected[:-2]+b'!\n' if fault == 'wire' else expected), 'raw stdout rewritten')
                    need(sim.receipts[provider['id']+'-worker-stderr.bin'] == (b'exact\xffstderr\r\n' if fault == 'stderr' else b''), 'raw stderr rewritten')
                record('G04', fault, 'refusal', bad)

            def append_control(fault=None):
                sim = model(); e = sim.e; e.active = dict(write_complete=False)
                before = data['inputs'][provider['intervention']['before']]
                after = data['inputs'][provider['intervention']['after']]
                mode = stat.S_IFREG | 0o600
                info = NS(st_dev=1, st_ino=2, st_size=before['bytes'], st_mtime_ns=3, st_ctime_ns=4,
                          st_mode=mode, st_uid=7, st_nlink=1)
                base = dict(bytes=before['bytes'], blob=before['blob'], identity=[1,2,before['bytes'],3,4,mode])
                e.case_files = {provider['provider']:deepcopy(base)}
                current = deepcopy(base); current['bytes'], current['blob'] = after['bytes'], after['blob']
                current['identity'][2:5] = [after['bytes'],5,6]
                reads = [(base, before['utf8'].encode()), (current, after['utf8'].encode())]
                if fault == 'before': reads[0] = (base, b'changed')
                if fault == 'identity': info.st_ino = 9
                if fault == 'mode': info.st_mode = stat.S_IFREG | 0o640
                calls = []
                def write(fd, raw): calls.append(('write', fd, raw)); return len(raw)
                with patch.object(m, 'read_file', side_effect=reads), patch.object(m.os, 'open', return_value=17) as opening, \
                     patch.object(m.os, 'fstat', return_value=info), patch.object(m.os, 'geteuid', return_value=7), \
                     patch.object(m.os, 'write', side_effect=write), patch.object(m.os, 'close', side_effect=lambda fd:calls.append(('close',fd))):
                    if fault is None:
                        m.Effects.append_lf(e, provider)
                        need(opening.call_args.args[1] & m.os.O_NOFOLLOW and calls == [('write',17,b'\n'),('close',17)], 'exact one no-follow write')
                        need(e.active['write_complete'] and e.report['planned_writes'] == 1 and
                             e.active['post_identity'] == current and sim.receipts[provider['id']+'-post-input.bin'] == after['utf8'].encode(), 'complete post-write receipt')
                    else:
                        refused(lambda:m.Effects.append_lf(e, provider))
                        need(not any(c[0] == 'write' for c in calls) and e.report['planned_writes'] == 0, 'write after ownership refusal')
            record('G05', 'descriptor-and-post-bytes', 'success', append_control)
            for fault in ('before', 'identity', 'mode'):
                record('G05', fault, 'refusal', lambda fault=fault: append_control(fault))
            for fault in ('class', 'reason', 'I1', 'write'):
                def classify(fault=fault):
                    sim = model(); sim.e.active = dict(write_complete=True, admitted=1, host=[{},{}])
                    error = SnapshotUnavailable('provider-changed')
                    if fault == 'class': error = ValueError('provider-changed')
                    if fault == 'reason': error = SnapshotUnavailable('other')
                    if fault == 'I1': sim.e.active['host'].pop()
                    if fault == 'write': sim.e.active['write_complete'] = False
                    need(sim.e.matches_expected(provider, error) is False, 'overbroad expected drift')
                record('G05', fault, 'refusal', classify)

            for fault in ('write', 'post-receipt'):
                def bad_write(fault=fault):
                    sim = model(fault)
                    need(not sim.call(provider), 'failed write/receipt admitted')
                    need(sim.e.report['first_failure']['type'] == 'OSError' and
                         sim.e.report['first_failure']['reason'] == ('selected fake write failure' if fault == 'write' else 'selected fake post-write receipt failure'), 'write first cause')
                    need(sim.e.report['planned_writes'] == sim.e.report['expected_drift_exceptions'] == 0, 'incomplete write counted')
                    need(len(sim.writes) == (0 if fault == 'write' else 1), 'retry/write count')
                record('G06', fault, 'refusal', bad_write)

            record('G07', 'ordinary-S_NAME-only', 'success', lambda: need(model().call(unused), 'unused-body ordinary refusal path'))
            for fault in ('objects', 'origins', 'prepares', 'workers', 'facts'):
                def extra(fault=fault):
                    sim = model(fault)
                    need(not sim.call(unused), 'forbidden unused work/facts accepted')
                    need(sim.e.report['returned_source_failures'] == 0 and
                         sim.e.report['worker_reported_observations'] == 0 and
                         len([1 for k,_ in sim.events if k == 'join']) == 1, 'forbidden work counted as Source success')
                record('G07', fault, 'refusal', extra)

            def secondary():
                sim = model('partial-receipt'); e = sim.e
                e.data['records'] = [provider, source]
                e.preflight = e.load_targets = e.stage = lambda: None
                # main must preserve timeout recorded before receipt failure;
                # every original raw byte that was successfully saved survives.
                with patch.object(m, 'Effects', return_value=e), \
                     patch.object(m, 'read_file', return_value=({}, b'fake build record')), \
                     patch.object(sys, 'argv', ['check.py','--source-revision','a'*40]), redirect_stderr(io.StringIO()):
                    rc = m.main()
                need(rc == 1 and e.report['first_failure'] == dict(type='PartialTimeout', reason='selected fake timeout'), 'first timeout replaced')
                need(any('receipt failure' in r['reason'] for r in e.report['failures']) and
                     any('guard failure' in r['reason'] for r in e.report['failures']) and
                     any('save failure' in r['reason'] for r in e.report['failures']), 'secondary failures missing')
                need(sim.receipts[provider['id']+'-worker-stdout.bin'] == b'partial\x00stdout' and
                     provider['id']+'-request.json' in sim.receipts and provider['id']+'-stdin.bin' in sim.receipts, 'recorded partial evidence lost')
                need(e.active['stdout']['path'].endswith('-worker-stdout.bin') and
                     e.active['request']['path'].endswith('-request.json') and
                     e.active['stdin']['path'].endswith('-stdin.bin'), 'partial report associations lost')
                need([v for k,v in sim.events if k == 'join'] == [provider['id']] and not sim.writes and
                     e.report['workers_completed'] == 0 and e.report['status'] == 'failed-owned-join-gate', 'partial became success/later actor')
                e.report['failures'][0]['reason'] = 'mutated secondary view'
                need(e.report['first_failure']['reason'] == 'selected fake timeout', 'first/secondary record alias')
            record('G08', 'first-and-secondary-causes', 'refusal', secondary)
        need(all(v == 0 for v in DENIED.values()), 'guarded effects were attempted')
    except BaseException as error:
        report['first_failure'] = dict(type=type(error).__name__, reason=str(error), completed_controls=len(rows))
    report['groups'] = [dict(id='G%02d'%i, controls=[r for r in rows if r['group'] == 'G%02d'%i]) for i in range(1,9)]
    report['successful_controls'] = sum(r['kind'] == 'success' for r in rows)
    report['refusal_controls'] = sum(r['kind'] == 'refusal' for r in rows)
    report['status'] = 'passed' if report['first_failure'] is None and len(rows) == 27 else 'failed'
    output = json.dumps(report, indent=2).encode()+b'\n'
    receipt.write(output)
    receipt.close()
    print(output.decode(), end='')
    return 0 if report['status'] == 'passed' else 1


if __name__ == '__main__':
    raise SystemExit(main())
