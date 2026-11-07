"""Focused controller helper checks; no target, staging tree or bundle encoding."""
import argparse
import ast
import base64
import builtins
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
from types import SimpleNamespace
import subprocess
import sys
import tempfile
from unittest.mock import patch

SOURCE_BLOB = 'e8f7e9e0782683c8011ccb43c725dcffe0ef2e51'
MANUAL_BLOB = 'dadedebdce6799cb848fc467f85593a8602bbfe6'


def need(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--controller', type=Path, required=True)
    parser.add_argument('--manual', type=Path, required=True, help='old independent assemble_manual.py output')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    source = args.controller.resolve(strict=True); source_raw = source.read_bytes()
    need(blob(source_raw) == SOURCE_BLOB, 'sealed controller changed')
    manual_raw = args.manual.read_bytes()
    need(blob(manual_raw) == MANUAL_BLOB, 'independent manual fixture changed')
    packet = args.root / 'surface/tests/context/scope-origins/captured/ordinary'
    cases = json.loads((packet / 'CASES.json').read_bytes())
    saved_spec = json.loads((packet / 'N13-SAVED-DATA.json').read_bytes())
    manual = json.loads(manual_raw)
    shadow = next(row['reply'] for row in manual['cases'] if row['case_id'] == 'shadow/run/5' and row['mode'] == 0)
    guards = dict(process=0, encoder=0, language_import=0, foreign_execution=0, network=0)
    checked = []
    real_import = builtins.__import__

    def deny(kind):
        def blocked(*unused_args, **unused_kwargs):
            guards[kind] += 1
            raise RuntimeError('forbidden pure operation: ' + kind)
        return blocked

    def guarded_import(name, *rest, **kwargs):
        if name == 'surface' or name.startswith('surface.'):
            return deny('language_import')(name)
        return real_import(name, *rest, **kwargs)

    def audit(event, event_args):
        if event in {'subprocess.Popen', 'os.system', 'os.posix_spawn', 'os.exec'}:
            deny('process')()
        if event.startswith('socket.'):
            deny('network')()
        if event == 'exec':
            name = event_args[0].co_filename
            if name != str(source) and ('/surface/' in name or name.startswith('vive-captured://')
                    or name.endswith(('/worker.py', '/profile_data.py', '/installation.py'))):
                deny('foreign_execution')(name)

    def refusal(label, function, contains):
        try:
            function()
        except ValueError as error:
            need(contains in str(error), label + ': wrong refusal ' + str(error))
        else:
            raise ValueError('accepted ' + label)
        checked.append(label)

    sys.addaudithook(audit)
    with patch.object(subprocess, 'Popen', deny('process')), patch.object(base64, 'b64encode', deny('encoder')), \
            patch.object(builtins, '__import__', guarded_import):
        spec = importlib.util.spec_from_file_location('_ordinary_controller_pure', source)
        module = importlib.util.module_from_spec(spec); sys.modules[spec.name] = module; spec.loader.exec_module(module)

        floating = next(row['request'] for row in cases['negative_workers'] if row['id'] == 'N01-float-span')
        encoded = module.request_bytes(floating); decoded = json.loads(encoded)
        need(b'11.0' in encoded and type(decoded['selection']['function_span'][0]) is float
             and decoded['selection']['function_span'][0] == 11.0, 'float request normalized')
        boolean = next(row['request'] for row in cases['negative_workers'] if row['id'] == 'N01-Boolean-function')
        need(type(json.loads(module.request_bytes(boolean))['selection']['function']) is bool, 'Boolean request normalized')
        refusal('nonfinite-request', lambda: module.request_bytes(dict(value=float('nan'))), 'JSON compliant')
        checked.append('request-float-and-Boolean-exact')

        raw = b'\x7fELFopaque'
        changed = b'\x7eELFopaque'
        xor = dict(base_bytes=len(raw), base_blob=blob(raw), operation=dict(kind='xor-byte', offset=0,
            mask=1, before=127, after=126), result_bytes=len(changed), result_blob=blob(changed))
        need(module.derive_fault(raw, xor) == changed and raw == b'\x7fELFopaque', 'xor derivation differs')
        append = dict(base_bytes=len(raw), base_blob=blob(raw), operation=dict(kind='append-bytes', hex='20'),
                      result_bytes=len(raw) + 1, result_blob=blob(raw + b' '))
        need(module.derive_fault(raw, append) == raw + b' ', 'append derivation differs')
        refusal('fault-base-hash', lambda: module.derive_fault(raw + b'!', xor), 'base differs')
        bad = copy.deepcopy(xor); bad['operation']['before'] = 0
        refusal('fault-byte-preimage', lambda: module.derive_fault(raw, bad), 'preimage differs')
        bad = copy.deepcopy(xor); bad['result_blob'] = '0' * 40
        refusal('fault-result-hash', lambda: module.derive_fault(raw, bad), 'output differs')
        checked.append('exact-small-byte-derivations-no-ELF-output')

        worker_ids = [row['id'] for row in cases['positives'] + cases['negative_workers']]
        plan = [dict(kind='calibration', case=name) for name in ('C-good-Reader', 'C-bogus-Core65')]
        plan += [dict(kind='worker', mode=mode, case=name) for mode in (0, 1) for name in worker_ids]
        for index, row in enumerate(plan):
            module.check_actor_order(dict(row), index, plan, 0 if index < 2 else 2)
        refusal('calibration-order', lambda: module.check_actor_order(plan[1], 0, plan, 0), 'order differs')
        refusal('worker-before-calibration-validation', lambda: module.check_actor_order(plan[2], 2, plan, 1), 'validate before workers')
        refusal('actor-mode', lambda: module.check_actor_order(dict(plan[2], mode=1), 2, plan, 2), 'order differs')
        refusal('extra-target', lambda: module.check_actor_order(plan[-1], 42, plan, 2), 'bound violated')
        checked.append('fixed42-metadata-order-no-outcomes')

        baseline = json.dumps(shadow, sort_keys=True)
        corruptions = list(module.old_faults(saved_spec, shadow))
        need(len(corruptions) == len({label for label, _, _ in corruptions}) == 156, 'saved operation enumeration differs')
        need(sum(reason == 'facts' for _, _, reason in corruptions) == 1
             and sum(reason == 'dependencies' for _, _, reason in corruptions) == 155,
             'saved operation reason counts differ')
        need(json.dumps(shadow, sort_keys=True) == baseline, 'saved baseline was mutated')
        need(2 * (3 + 2 * len(corruptions)) == 630, 'saved call bound differs')
        for _, changed, _ in corruptions:
            need(json.dumps(changed, sort_keys=True) != baseline, 'unchanged saved mutation')
        bad = copy.deepcopy(saved_spec); bad['descriptor_leaf_operations'][0]['original_type'] = 'int'
        refusal('saved-leaf-type', lambda: list(module.old_faults(bad, shadow)), 'type differs')
        checked.append('156-independent-copy-operations-and630-call-equation')

        with tempfile.TemporaryDirectory(prefix='ordinary-controller-pure-') as temporary:
            root = Path(temporary); out = root / 'owned'; case_root = root / 'new'; out.mkdir(); case_root.mkdir()
            controller = module.Controller.__new__(module.Controller)
            controller.root, controller.out, controller.case_root = root, out, case_root
            controller.head = 'a' * 40; controller.protected = {}; controller.external = {}
            controller.report = dict(actors=[], files=[], inputs=[], guards=[], failures=[], first_failure=None,
                calibrations_validated=0, actor_plan=plan)
            # Tiny opaque data only; no historical image or selected /tmp path.
            archive = root / 'archive'; archive.mkdir()
            original_path = archive / 'original.data'; original_path.write_bytes(b'plain-transport-data')
            original_path.chmod(0o644)
            original_stamp, original_raw = module.inspect_file(original_path, retain=True)
            target = case_root / 'query/calibration.elf'
            controller.external[original_path] = original_stamp
            controller.transport = dict(original_image=dict(path='archive/original.data', bytes=len(original_raw),
                blob=blob(original_raw), mode_at_review=0o644), owned_image=dict(path=str(target),
                bytes=len(original_raw), blob=blob(original_raw), mode=0o700, fresh=True))
            fchmods = []; real_fchmod = os.fchmod
            def record_fchmod(fd, mode):
                value = os.fstat(fd); fchmods.append((value.st_dev, value.st_ino, mode))
                real_fchmod(fd, mode)
            with patch.object(os, 'fchmod', record_fchmod):
                controller.stage_calibration_image()
            executable_stamp, tiny_raw = module.inspect_file(target, retain=True)
            need(tiny_raw == original_raw and executable_stamp == controller.protected[target]
                 and executable_stamp['identity'][-1] & 0o7777 == 0o700,
                 'fresh execute mode was not included in final protected stamp')
            need(fchmods == [(executable_stamp['identity'][0], executable_stamp['identity'][1], 0o700)],
                 'execute mode did not use only the fresh owned FD')
            checked.append('fresh-tiny-exec-copy-FD0700-before-stamp')
            need(module.inspect_file(original_path)[0] == original_stamp
                 and controller.report['calibration_transport']['original']['identity'] == original_stamp['identity'],
                 'archived data bytes/mode/identity changed')
            checked.append('original-tiny0644-identity-and-bytes-unchanged')
            refusal('existing-exec-collision', controller.stage_calibration_image, 'preexisting owned input')
            need(module.inspect_file(target)[0] == executable_stamp
                 and module.inspect_file(original_path)[0] == original_stamp, 'collision changed an input')
            controller.transport['owned_image']['path'] = str(root / 'foreign.data')
            refusal('foreign-calibration-root', controller.stage_calibration_image, 'transport differs')
            need(not (root / 'foreign.data').exists(), 'foreign calibration output was created')
            controller.transport['owned_image']['path'] = str(target)
            refusal('foreign-owned-exec-root', lambda: controller.own(root / 'foreign.data', b'x', mode=0o700),
                    'outside owned roots')
            for wrong_mode in (True, 0o644, 0o777):
                refusal('owned-mode-' + str(wrong_mode), lambda mode=wrong_mode:
                        controller.own(case_root / 'invalid-mode.data', b'x', mode=mode), 'invalid owned file mode')
            need(not (case_root / 'invalid-mode.data').exists(), 'invalid mode created output')
            original_path.chmod(0o600)
            controller.external[original_path] = module.inspect_file(original_path)[0]
            refusal('archived-mode-differs', controller.stage_calibration_image, 'archived calibration image changed')
            original_path.chmod(0o644)
            controller.external = {}
            controller.own(case_root / 'controlled.data', b'first-data')
            controller.own(case_root / 'controlled.data', b'replacement-data', replace=True)
            need((case_root / 'controlled.data').read_bytes() == b'replacement-data', 'controlled data staging failed')
            checked.append('controlled-owned-data-replacement')
            controller.own(case_root / 'input.data', b'opaque-data')
            stamp, content = module.inspect_file(case_root / 'input.data', retain=True)
            need(content == b'opaque-data' and stamp['blob'] == blob(content), 'regular data stamp differs')
            original = stamp
            replacement = case_root / 'replacement.data'; replacement.write_bytes(content); replacement.replace(case_root / 'input.data')
            need(module.inspect_file(case_root / 'input.data')[0] != original, 'equal-byte replacement identity hidden')
            refusal('owned-equal-byte-retarget', lambda: controller.own(case_root / 'input.data', content, replace=True), 'changed before staging')
            refusal('outside-owned-roots', lambda: controller.own(root / 'outside.data', b'x'), 'outside owned roots')
            link = root / 'alias.data'; link.symlink_to(case_root / 'input.data')
            refusal('canonical-file-link', lambda: module.inspect_file(link), 'redirected input')
            tree = root / 'metadata'; tree.mkdir(); (tree / 'one.data').write_bytes(b'one')
            before = module.tree_stamp(tree); (tree / 'two.data').write_bytes(b'two')
            need(module.tree_stamp(tree) != before, 'new metadata member hidden')
            checked.append('canonical-identity-byte-and-owned-boundaries')

            # Harmless data staging only: no .vive fixture and no selected /tmp root.
            controller.packet_raw = {'opaque': b'plain-data'}
            request = dict(source=str(case_root / 'float.data'), selection=dict(function_span=[11.0, 1, 11, 7]))
            controller.reader = SimpleNamespace(expected_request=lambda unused: copy.deepcopy(request))
            directory = out / 'stage'; directory.mkdir()
            controller.stage_worker(dict(id='data-only', source_fixture='opaque'), directory)
            forwarded = json.loads((directory / 'request.json').read_bytes())
            need(type(forwarded['selection']['function_span'][0]) is float, 'staging erased request float')
            checked.append('durable-data-request-float')

            controller.protected = {}
            controller.runtime = dict(interpreter=dict(canonical=str(case_root / 'input.data')))
            invocation = root / 'python.data'; invocation.symlink_to(case_root / 'input.data')
            controller.interpreter_link = (invocation, module.identity(invocation.lstat()))
            controller.git = lambda *args: (controller.head + '\n').encode() if args == ('rev-parse', 'HEAD') else b''
            controller.guard('stable', full_external=True)
            other = case_root / 'other.data'; other.write_bytes(content)
            invocation.unlink(); invocation.symlink_to(other)
            refusal('final-invocation-link', lambda: controller.guard('changed-link', full_external=True), 'link changed')
            del controller.interpreter_link
            controller.corpus = tree; controller.corpus_before = module.tree_stamp(tree)
            (tree / 'one.data').write_bytes(b'changed')
            refusal('original-corpus-immutable', lambda: controller.guard('changed-corpus'), 'corpus/installation changed')
            del controller.corpus_before
            controller.namespace_before = controller.namespace()
            cache = root / 'surface/compiler/__pycache__'; cache.mkdir(parents=True); (cache / 'opaque.data').write_bytes(b'cache')
            refusal('source-cache-immutable', lambda: controller.guard('changed-cache'), 'namespace/cache changed')
            del controller.namespace_before

            # A manually supplied timeout exercises receipts, not a fake campaign.
            class TimeoutInput:
                def run_process(self, *unused_args, **unused_kwargs):
                    raise subprocess.TimeoutExpired(['data-only'], 1, output=b'partial-out', stderr=b'partial-error')
            controller.process = TimeoutInput()
            controller.report.update(actors=[], actor_plan=plan, calibrations_validated=0, failures=[], first_failure=None)
            def boundary(label, **unused):
                if label.startswith('after-error:'):
                    raise ValueError('manual final guard failure')
            controller.guard = boundary
            directory = out / 'timeout'; directory.mkdir()
            actor = dict(plan[0], argv=['/manual/approved-elf'], cwd=str(root), environment={})
            try:
                controller.invoke(actor, directory, timeout=1)
            except subprocess.TimeoutExpired:
                pass
            else:
                raise ValueError('manual timeout was swallowed')
            need((directory / 'stdout.bin').read_bytes() == b'partial-out'
                 and (directory / 'stderr.bin').read_bytes() == b'partial-error', 'timeout streams lost')
            need(controller.report['first_failure']['type'] == 'TimeoutExpired'
                 and len(controller.report['failures']) == 2, 'first failure overwritten by final guard')
            checked.append('manual-timeout-streams-and-first-failure-preserved')

        tree = ast.parse(source_raw)
        calls = [node for node in ast.walk(tree) if isinstance(node, ast.Call)]
        need(not any(isinstance(node.func, ast.Attribute) and node.func.attr in ('b64encode', 'capture') for node in calls),
             'controller introduced encoder/capture')
        run = next(node for node in ast.walk(tree) if isinstance(node, ast.FunctionDef) and node.name == 'run')
        sequence = [node.value.func.attr for node in run.body if isinstance(node, ast.Expr)
                    and isinstance(node.value, ast.Call) and isinstance(node.value.func, ast.Attribute)]
        need(sequence[:3] == ['run_calibrations', 'run_workers', 'run_saved_controls'], 'target phases reordered')
        need(not any(isinstance(node, ast.ImportFrom) and node.module and node.module.startswith('surface')
                     for node in ast.walk(tree)), 'controller imports language namespace')
        checked.append('fixed-phase-source-and-no-encoder-language-import')
    need(not any(guards.values()), 'forbidden operation attempted')
    need(not any(name == 'surface' or name.startswith('surface.') for name in sys.modules), 'language entered namespace')
    result = dict(status='pure-controller-helpers-pass', optimization=sys.flags.optimize, source_blob=SOURCE_BLOB,
        checks=checked, guards=guards, actual_targets_queries_captures_bundle_encodings_languages=0,
        limits='Focused manual metadata/data helpers only; no preflight, real source staging, installed corpus read, target outcomes or cohort qualification')
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print('PASS: ' + str(len(checked)) + ' focused controller helper checks; forbidden guards zero')


if __name__ == '__main__':
    main()
