"""A-runtime pure data/fake-actor controls. Never launch/stage a real target."""
import argparse
import base64
import builtins
from copy import deepcopy
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
from types import SimpleNamespace
from unittest.mock import patch


def need(value, message):
    if not value:
        raise ValueError(message)


def wire(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--approval', type=Path, required=True)
    parser.add_argument('--build-report', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    checked_sources = {str(base / 'check.py'), str(base / 'receiver.py')}
    guards = dict(process=0, language=0, encoder=0, network=0, foreign_exec=0, real_signal=0)
    checked = []
    real_import = builtins.__import__
    def denied(kind):
        def blocked(*unused, **unused_kw):
            guards[kind] += 1
            raise RuntimeError('forbidden pure operation: ' + kind)
        return blocked
    def imports(name, *rest, **kwargs):
        if name == 'surface' or name.startswith('surface.'):
            return denied('language')(name)
        return real_import(name, *rest, **kwargs)
    def audit(event, values):
        if event in ('subprocess.Popen', 'os.system', 'os.posix_spawn', 'os.exec', 'os.fork'):
            denied('process')()
        if event.startswith('socket.'):
            denied('network')()
        if event in ('os.kill', 'os.killpg'):
            denied('real_signal')()
        if event == 'exec':
            filename = values[0].co_filename
            if filename not in checked_sources and (
                    '/surface/' in filename or filename.startswith('vive-captured://')):
                denied('foreign_exec')()
    sys.addaudithook(audit)
    def refuse(label, function, fragment):
        try:
            function()
        except (ValueError, TypeError) as error:
            need(fragment in str(error), label + ': wrong refusal ' + str(error))
        else:
            raise ValueError('accepted corruption: ' + label)
        checked.append(label)
    with patch.object(subprocess, 'Popen', denied('process')), patch.object(base64, 'b64encode', denied('encoder')), patch.object(builtins, '__import__', imports), patch.object(signal, 'signal', denied('real_signal')):
        spec = importlib.util.spec_from_file_location('_A_pure_controller', base / 'check.py')
        module = importlib.util.module_from_spec(spec); sys.modules[spec.name] = module; spec.loader.exec_module(module)
        d = module.d
        receiver = d.Receiver((args.plan / 'OBSERVATIONS.json').read_bytes())
        groups = receiver.groups(); plan = d.actor_plan(groups)
        need(len(plan) == 176 and [sum(p['kind'] == k for p in plan) for k in ('check', 'snapshot', 'denial', 'export', 'build', 'Reference', 'native')]
             == [62, 6, 12, 4, 8, 28, 56], 'fixed actor inventory differs')
        need(sum(len(g['rows']) for g in groups) == 28 and len(receiver.rows()) == 14, 'independent histories/expanded observations confused')
        checked.append('fixed4artifacts14histories176actors8builds')
        damaged = deepcopy(groups); damaged.reverse()
        refuse('artifact-order', lambda: d.actor_plan(damaged), 'artifact order')
        damaged = deepcopy(groups); damaged[0]['rows'].pop()
        refuse('missing-history', lambda: d.actor_plan(damaged), 'complete176')
        with patch.object(module, 'ROOT_EXECUTION_SELECTION', None):
            refuse('pending-Root-execution-selector', module.selected_execution, 'selection pending')
            refuse('pending-before-constructor-files', lambda: module.Controller(SimpleNamespace()), 'selection pending')

        approval_raw, build_raw = args.approval.read_bytes(), args.build_report.read_bytes()
        module.exact_object(approval_raw, dict(bytes=10000, blob='387a274cb27e36d5a228f597b445522559055700'), 'fixed372c approval fixture')
        module.exact_object(build_raw, dict(bytes=732446, blob='87a04069ddcc987b42b90748373d8cea45667faa'), 'fixed87a actual build fixture')
        approval = d.decode(approval_raw, metadata=True); build = d.decode(build_raw, metadata=True)
        actual, selected = build['critical_inputs'], approval['build']['critical_inputs']
        need(sum('file' in row for row in actual) == 15 and all(set(row) == {'path', 'mode', 'kind', 'object'} for row in selected), 'fixed actual/approval shape drift')
        need(not d.equal(actual, selected), 'retained v1 R01 no longer demonstrates whole-row mismatch')
        before = deepcopy(actual)
        module.validate_critical_inputs(actual, selected)
        need(d.equal(actual, before), 'actual complete file facts were dropped or rewritten')
        checked.append('actual87a18-Git-projections-with15-full-file-facts')
        class ReachedGitBoundary(Exception):
            pass
        binder = module.Controller.__new__(module.Controller)
        binder.a = SimpleNamespace(source_revision='1' * 40)
        def stopped_git(*args):
            need(args == ('rev-parse', '1' * 40 + ':core'), 'unexpected first mocked bind_tools Git read')
            raise ReachedGitBoundary()
        binder.git = stopped_git
        try:
            binder.bind_tools(approval, build, None)
        except ReachedGitBoundary:
            checked.append('actual-shape-bind_tools-reaches-first-mocked-Git-read')
        else:
            raise ValueError('bind_tools swallowed the mocked Git boundary')
        damaged = deepcopy(actual); damaged[3]['object'] = '0' * 40
        refuse('actual-critical-wrong-Git-object', lambda: module.validate_critical_inputs(damaged, selected), 'critical Git inputs differ')
        damaged = deepcopy(actual); damaged.append(deepcopy(actual[0]))
        refuse('actual-critical-extra-row', lambda: module.validate_critical_inputs(damaged, selected), 'complete18')
        damaged_build = deepcopy(build)
        next(row for row in damaged_build['critical_inputs'] if 'file' in row)['file']['blob'] = '0' * 40
        damaged_raw = module.canonical(damaged_build)
        refuse('actual-full-file-facts-still-bound-by87a', lambda: module.exact_object(damaged_raw, dict(blob='87a04069ddcc987b42b90748373d8cea45667faa'), 'fixed build'), 'fixed build blob')
        need(args.approval.read_bytes() == approval_raw and args.build_report.read_bytes() == build_raw, 'fixed data fixture changed')

        for row in receiver.rows():
            for kind, key in (('Reference', 'expected_reference'), ('native', 'expected_native_REPORT')):
                receiver.receive(kind, row['id'], stdout=wire(row[key]), stderr=b'', returncode=0)
        checked.append('28manual-wire-classifiers-not-runtime')
        trap = next(row for row in receiver.rows() if row['id'].startswith('R08-'))
        bad = deepcopy(trap['expected_reference']); bad['fault'] = 'actual CoreFault'
        refuse('CoreFault-is-not-SourceTrap', lambda: receiver.receive('Reference', trap['id'], stdout=wire(bad), stderr=b'', returncode=0), 'differs')
        refuse('nonzero-process-is-not-trap', lambda: receiver.receive('Reference', trap['id'], stdout=wire(trap['expected_reference']), stderr=b'', returncode=1), 'process failure')
        bad = deepcopy(trap['expected_native_REPORT']); bad['outputs_after'] = [0, 0, 0]
        refuse('false-call-write-exposure', lambda: receiver.receive('native', trap['id'], stdout=wire(bad), stderr=b'', returncode=0), 'differs')
        bad = deepcopy(trap['expected_native_REPORT']); bad['physical']['read_and_close_use_exact_opened_file'] = False
        refuse('wrong-physical-FILE-identity', lambda: receiver.receive('native', trap['id'], stdout=wire(bad), stderr=b'', returncode=0), 'differs')
        bad = deepcopy(trap['expected_native_REPORT']); bad['finalizations'] = 2
        refuse('consumed-close-retry', lambda: receiver.receive('native', trap['id'], stdout=wire(bad), stderr=b'', returncode=0), 'differs')
        guard = next(row for row in receiver.rows() if row['id'].startswith('R10-'))
        bad = deepcopy(guard['expected_native_REPORT']); bad['physical']['live_before_open'] = 0
        refuse('input64-null-is-not-open-refusal0', lambda: receiver.receive('native', guard['id'], stdout=wire(bad), stderr=b'', returncode=0), 'differs')
        error0 = next(row for row in receiver.rows() if row['id'].startswith('A02-'))
        bad = deepcopy(error0['expected_reference']); bad['words'] = [0, 0]
        refuse('Err0-is-not-Ok0', lambda: receiver.receive('Reference', error0['id'], stdout=wire(bad), stderr=b'', returncode=0), 'differs')
        bad = deepcopy(trap['expected_native_REPORT']); bad['ok'] = 0
        refuse('Boolean-integer-distinction', lambda: receiver.receive('native', trap['id'], stdout=wire(bad), stderr=b'', returncode=0), 'differs')
        refuse('duplicate-JSON-key', lambda: d.decode(b'{"ok":false,"ok":false}'), 'duplicate')
        refuse('nonfinite-JSON', lambda: d.decode(b'{"word":NaN}'), 'nonfinite')
        refuse('fractional-JSON', lambda: d.decode(b'{"word":1.0}'), 'fractional')
        refuse('extra-wire-record', lambda: receiver.receive('Reference', trap['id'], stdout=wire(trap['expected_reference']) + b'\n', stderr=b'', returncode=0), 'one complete LF')

        iface = dict(procedures=[], nominals=[], future=dict(leaf=True))
        snap = dict(version=1, entry='/manual/only.data', sources=[['/manual/only.data', 'plain']], interface=iface)
        d.receive_snapshot(wire(snap), returncode=0, stderr=b'', entry='/manual/only.data', sources=snap['sources'], interface=iface)
        changed = deepcopy(snap); del changed['interface']['future']
        refuse('complete-snapshot-unknown-field-preserved', lambda: d.receive_snapshot(wire(changed), returncode=0, stderr=b'', entry='/manual/only.data', sources=snap['sources'], interface=iface), 'differs')
        changed = deepcopy(snap); changed['version'] = True
        refuse('snapshot-exact-version-type', lambda: d.receive_snapshot(wire(changed), returncode=0, stderr=b'', entry='/manual/only.data', sources=snap['sources'], interface=iface), 'differs')
        denial_paths = dict(entry=Path('/manual/client.vive'), declaring_provider=Path('/manual/provider.vive'))
        denial = b"/manual/client.vive: foreign symbol 'raw_open' requires host trust for declaring module '/manual/provider.vive'\n"
        d.receive_denial(returncode=1, stdout=b'', stderr=denial, **denial_paths)
        d.receive_denial(returncode=1, stdout=b'', stderr=denial.replace(b'raw_open', b'another_raw_symbol'), **denial_paths)
        checked.append('grant-denial-canonical-origin-with-symbol-free')
        refuse('earlier-admission-is-not-grant-cause', lambda: d.receive_denial(returncode=1, stdout=b'', stderr=b'invalid source', **denial_paths), 'different cause')
        refuse('grant-refusal-cannot-publish-C', lambda: d.receive_denial(returncode=1, stdout=b'partial C', stderr=denial, **denial_paths), 'different cause')
        refuse('grant-refusal-unrelated-declaring-module', lambda: d.receive_denial(returncode=1, stdout=b'',
            stderr=denial.replace(b'/manual/provider.vive', b'/unrelated/other.vive'), **denial_paths), 'different cause')
        refuse('grant-refusal-unrelated-entry-module', lambda: d.receive_denial(returncode=1, stdout=b'',
            stderr=denial.replace(b'/manual/client.vive', b'/unrelated/client.vive'), **denial_paths), 'different cause')
        correct = b'bool vive_r2_entry(uint64_t a, uint64_t *b, uint64_t *c) { return true; }\n'
        d.validate_c_export(correct)
        refuse('typed-ABI-no-void-pointer', lambda: d.validate_c_export(correct.replace(b'uint64_t *b', b'void *b')), 'type/order')
        refuse('typed-ABI-prototype-mismatch', lambda: d.validate_c_export(b'bool vive_r2_entry(uint64_t a);\n' + correct), 'arity')
        checked.append('typed-real-pointer-definition-and-prototype')
        inline = 'proc surface_export in val input:word tag?:word payload?:word ok = tag payload err =\n'
        shared = inline.replace('val ', '')
        need(d.source_interface(inline, dict(procedures=[], nominals=[]), 'inline')['procedures'][0]['formals'][0]['valueInput'] is True, 'inline val convention lost')
        need('valueInput' not in d.source_interface(shared, dict(procedures=[], nominals=[]), 'shared')['procedures'][0]['formals'][0], 'shared val was invented')
        checked.append('inline-shared-valueInput-distinct')
        text = 'import ../inputs/provider.vive\n# unchanged\nproc target\n'
        changed, proof = d.project_import(text, Path('/manual/old/client.vive'), Path('/manual/new/client.vive'), Path('/manual/inputs/provider.vive'), Path('/manual/script/provider.vive'))
        need(changed.replace(proof['after'], proof['before'], 1) == text, 'sole import inverse differs')
        refuse('second-import-rejected', lambda: d.project_import(text + 'import other.vive\n', Path('/manual/old/client.vive'), Path('/manual/new/client.vive'), Path('/manual/inputs/provider.vive'), Path('/manual/script/provider.vive')), 'unexpected import')
        checked.append('sole-reversible-import-no-source-files')

        with tempfile.TemporaryDirectory(prefix='A-runtime-pure-data-') as temp:
            root = Path(temp); out = root / 'metadata'; out.mkdir()
            python_data = root / 'selected-python.data'
            python_data.write_bytes(b'not an executable; association data only')
            python_record = dict(logical=str(python_data), path=str(python_data))
            with patch.object(module.sys, 'executable', str(python_data)):
                module.validate_controller_python(python_record)
                checked.append('actual-controller-Python-association-positive')
                refuse('different-controller-logical-alias', lambda: module.validate_controller_python(
                    dict(logical=str(root / 'other-alias'), path=str(python_data))), 'logical association')
                refuse('different-controller-canonical-target', lambda: module.validate_controller_python(
                    dict(logical=str(python_data), path=str(root / 'other-target'))), 'canonical association')
            signal_calls = []
            future_root = root / 'standalone-data'; future_root.mkdir()
            future_out = future_root / '.local/object-model-research/manual-metadata-only'
            future_out.parent.mkdir(parents=True)
            def fake_reset(signum, handler):
                need(not future_out.exists(), 'signal reset occurred after initialization writes')
                signal_calls.append((signum, handler))
            with patch.object(module, 'selected_execution', return_value={'git': '1' * 40}), \
                 patch.object(module.sys, 'platform', 'linux'), \
                 patch.object(module.sys, 'version_info', (3, 12, 7)), \
                 patch.object(module.sys, 'implementation', SimpleNamespace(name='cpython')), \
                 patch.object(module.signal, 'signal', fake_reset):
                initialized = module.Controller(SimpleNamespace(root=future_root, artifacts=future_out, source_revision='1' * 40))
            need(signal_calls == [(signal.SIGCHLD, signal.SIG_DFL)] and initialized.report['commands'] == [], 'standalone initialization reset/order differs')
            checked.append('standalone-fake-SIGCHLD-reset-before-processes-and-writes')
            with patch.object(module.sys, 'platform', 'linux'), patch.object(module.sys, 'version_info', (3, 12, 8)):
                refuse('unreviewed-Python-signal-branch', module.initialize_sigchld, 'reviewed CPython3.12.7')
            controller = module.Controller.__new__(module.Controller)
            controller.root = root; controller.out = out; controller.protected = {}; controller.namespaces = {}; controller.tools_facts = {}
            controller.groups = groups; controller.reader = root / 'provider.data'
            controller.tools = {name: '/manual/' + name for name in ('vive', 'declarations', 'nativeC', 'cc', 'lake', 'lean')}
            controller.env = {'LEAN_NUM_THREADS': '1'}; controller.owned = []
            for group in groups:
                directory = out / group['id']; group.update(core=directory / 'generated.data', unity=directory / 'unity.data',
                    source_path=directory / 'authored.data', binaries={mode: directory / ('native-' + mode + '.data') for mode in d.MODES})
                controller.owned.extend(group['binaries'].values())
                for number, row in enumerate(group['rows']):
                    row['_script'] = directory / str(number) / 'provider.data'; row['_client'] = directory / str(number) / 'client.data'
            actual_plan = controller.register_plan()
            need(len(actual_plan) == 176 and len(controller.owned) == 8, 'closed argv/owned-output plan')
            need(all('-Werror=implicit-function-declaration' in p['argv'] and '-Werror=incompatible-pointer-types' in p['argv']
                     for p in actual_plan if p['kind'] == 'build'), 'fatal C type checks lost')
            grants = [p for p in actual_plan if p['kind'] == 'export']
            need(all(p['argv'][-1] == str(controller.reader) for p in grants), 'positive grant does not name declaring provider')
            checked.append('176argv-records-8paths-no-targets')
            controller.report = dict(commands=[], files=[], guards=[], failures=[], first_failure=None, built_outputs=[], cleanup=[])
            controller.plans = actual_plan
            controller.validate_actor(actual_plan[0])
            original_argv = actual_plan[0]['argv'][0]
            actual_plan[0]['argv'][0] = '/manual/substituted-program'
            refuse('in-place-plan-argv-mutation', lambda: controller.validate_actor(actual_plan[0]), 'registered actor')
            actual_plan[0]['argv'][0] = original_argv
            controller.validate_actor(actual_plan[0])
            checked.append('restored-registered-plan-positive')
            r08 = next(row for row in actual_plan if row['kind'] == 'Reference'
                       and row['history'] == 'R08-recovery-close-done-guard-after-consumption')
            r09 = next(row for row in actual_plan if row['kind'] == 'Reference'
                       and row['history'] == 'R09-recovery-close-error-guard-after-consumption')
            need(receiver.rows()[7]['expected_reference'] == receiver.rows()[8]['expected_reference'],
                 'independent R08/R09 output equality no longer holds')
            controller.report['commands'] = [None] * actual_plan.index(r08)
            r08['argv'], r09['argv'] = r09['argv'], r08['argv']
            refuse('equal-output-R08-R09-Reference-argv-swap', lambda: controller.validate_actor(r08), 'registered actor')
            r08['argv'], r09['argv'] = r09['argv'], r08['argv']
            controller.validate_actor(r08)
            controller.report['commands'] = []
            for kind in ('native', 'build'):
                candidate = deepcopy(next(row for row in actual_plan if row['kind'] == kind))
                if kind == 'native':
                    candidate['argv'][0] = '/manual/different-native'
                else:
                    candidate['argv'][-1] = '/manual/different-output'
                controller.registered_plan = (module.canonical(candidate),)
                refuse(kind + '-explicit-output-association', lambda: controller.validate_actor(candidate), 'association changed')
            controller.built = {}; controller.stage = 'manual'
            class TimeoutInput:
                def run_process(self, *unused, **unused_kw):
                    raise subprocess.TimeoutExpired(['manual-data-only'], 1, output=b'partial-out', stderr=b'partial-error')
            controller.process = TimeoutInput()
            spec = dict(label='manual-data-only', kind='check', argv=['/manual/no-exec'], cwd=str(root), environment={}, timeout=1)
            controller.plans = [spec]
            controller.registered_plan = (module.canonical(spec),)
            def guarded(label, **unused):
                if label.startswith('after-error:'):
                    raise ValueError('manual secondary guard failure')
            controller.guard = guarded
            try:
                controller.run_actor(spec)
            except subprocess.TimeoutExpired:
                pass
            else:
                raise ValueError('fake timeout was swallowed')
            need(controller.report['first_failure']['type'] == 'TimeoutExpired' and len(controller.report['failures']) == 2, 'secondary failure replaced first failure')
            need((out / 'commands/manual-data-only/stdout.bin').read_bytes() == b'partial-out', 'partial stdout lost')
            checked.append('fake-timeout-streams-and-first-failure')
            payload = out / 'output.data'; payload.write_bytes(b'opaque produced data')
            controller.owned = [payload]; controller.built[payload] = dict(module.facts(payload), completed_build=False)
            controller.retirement = SimpleNamespace(active_consumers=lambda path, inspections: [123])
            refuse('active-output-not-retired', lambda: controller.retire(payload, 'fake'), 'active native')
            need(payload.exists(), 'active fake output removed')
            controller.retirement = SimpleNamespace(active_consumers=lambda path, inspections: [])
            controller.retire(payload, 'fake')
            need(not payload.exists() and controller.report['cleanup'][-1]['built']['completed_build'] is False, 'partial fake output not safely retired')
            checked.append('partial-output-custody-retirement-data-only')
            def final_failure(label, **kwargs):
                need(label == 'failure-final' and kwargs == dict(discovery=True, full_tools=True), 'failure final guard omitted full closure')
                raise ValueError('manual failure-final guard refusal')
            controller.guard = final_failure
            controller.cleanup()
            need(controller.report['first_failure']['type'] == 'TimeoutExpired' and
                 controller.report['failures'][-1]['stage'] == 'failure-final-guard' and
                 controller.report['remaining_outputs'] == [], 'failure final guard lost first failure/output accounting')
            checked.append('failure-final-full-guard-preserves-first-failure')
    need(not any(guards.values()), 'forbidden pure operation attempted')
    need(not any(name == 'surface' or name.startswith('surface.') for name in sys.modules), 'language namespace imported')
    report = dict(status='pure-A-runtime-controls-pass', optimization=sys.flags.optimize, checks=checked,
        guards=guards, real_processes_queries_language_imports_staging_builds_native_models=0,
        saved_build_fixture=dict(approval_blob='387a274cb27e36d5a228f597b445522559055700', build_blob='87a04069ddcc987b42b90748373d8cea45667faa', critical_Git_rows=18, complete_blob_file_rows=15),
        limit='Manual data and fake actor/retirement metadata only; no current-tool or runtime qualification.')
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print('PASS: ' + str(len(checked)) + ' pure A-runtime controls; all guards zero')


if __name__ == '__main__':
    main()
