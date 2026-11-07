# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Fixed in-memory approval and AST controls; never capture or execute members."""
import argparse
import ast
import base64
import builtins
from contextlib import ExitStack
from copy import deepcopy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from unittest.mock import patch

APPROVAL_GIT = 'ce2dcb39b0e3e3c4d673e12b971c1076ceb06590'
PREFIX = 'surface/tests/context/scope-origins/captured/'
BASE_GIT = '29ceb84e8f7352fdcfb1dfd5069b660d1dec589c'
BASE_BLOB = '86beba47be8d0527f4b827c1cded92b6558d9323'
FIXED = {
 'N04-absolute-label': (16124, '6287890f907229d5b5d0ab951b4c767de998f374',
    'worker_absolute_label.py', 14443, '082b52bc9fa9786ba26e666c08a1f88774f00247', 493257),
 'N04-omitted-trace': (16123, '2a2f0152febc20fcb74cb55858e23a377d196064',
    'worker_omitted_trace.py', 14373, '9956f7ce789e63467f884e826b1dcad9b60b7f41', 493187),
 'N08-closed-session': (16124, '3f03e599921b54466da459481ca577516d241125',
    'worker_closed_session.py', 14469, '3f75b80b9b1cb38c8da08a13fcc26c4dfebfdccc', 493283),
}


def require(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def static_closure(profile, worker_raw, policy_raw, closure, all_literal):
    """Inspect frozen source as data; do not evaluate policy or compiler modules."""
    tree = ast.parse(worker_raw)
    roots = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom) and node.module and node.module.startswith('surface.'):
            if node.module in ('surface.compiler', 'surface.tools'):
                roots.update(node.module + '.' + item.name for item in node.names)
            else:
                roots.add(node.module)
        if isinstance(node, ast.Call):
            require(not (isinstance(node.func, ast.Name) and node.func.id in ('exec', 'eval', '__import__'))
                    and not (isinstance(node.func, ast.Attribute) and node.func.attr == 'import_module'),
                    'unexpected worker dynamic execution/import')
    require(roots - {'surface.tools.profile_data'} == set(all_literal['roots']), 'changed frozen import roots')
    edges = {}
    for edge in closure['local_import_edges']:
        edges.setdefault(edge['source'], []).append(edge['target'])
    reached, pending = set(), list(roots)
    while pending:
        name = pending.pop()
        if name not in reached:
            reached.add(name); pending.extend(edges.get(name, ()))
    actual = {row['module']: row['blob'] for row in profile['members'] if row['module'].startswith('surface.compiler')}
    expected = {row['module']: row['blob'] for row in closure['compiler']}
    require(actual == expected and len(actual) == 39, 'static compiler closure differs')
    require({name for name in reached if name.startswith('surface.compiler')} == set(expected),
            'static reachable compiler set differs')
    require(len(profile['members']) == 43, 'static total closure differs')
    values = {}
    for node in ast.parse(policy_raw).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if node.targets[0].id in ('COMPILER_OBJECTS', 'QUERY_OBJECTS', 'CAPTURE_MEMBERS'):
                values[node.targets[0].id] = ast.literal_eval(node.value)
    require(values['COMPILER_OBJECTS'] == expected and values['CAPTURE_MEMBERS'] == 43
            and values['QUERY_OBJECTS'] == {row['module']: row['blob'] for row in closure['query_helpers']},
            'literal policy closure differs')
    return sorted(expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    sys.dont_write_bytecode = True
    recipe_path = Path(__file__).resolve().with_name('installation.py')
    packet = args.root / PREFIX
    baseline_raw = (packet / 'approval.json').read_bytes()
    require(len(baseline_raw) == 15970 and blob(baseline_raw) == BASE_BLOB, 'independent baseline fixture differs')
    baseline = json.loads(baseline_raw)
    frozen_static = {}
    for name, size, digest in (
        ('CLOSURE.json', 43127, '4fcc04c3f5c0d284664f1a8667f656bc2ebae9d3'),
        ('CLOSURE-ALL-LITERAL.json', 33872, '59579d60d21c426c55fd3e8f9bef7beea946f70d'),
    ):
        raw = (packet / name).read_bytes()
        require(len(raw) == size and blob(raw) == digest, 'frozen static closure fixture differs')
        frozen_static[name] = json.loads(raw)
    closure, all_literal = frozen_static['CLOSURE.json'], frozen_static['CLOSURE-ALL-LITERAL.json']
    policy_raw = (packet / 'profile_data.py').read_bytes()
    require(blob(policy_raw) == '2209228827127beed386f5f3639a7f333c2b0544', 'fixed policy source differs')
    healthy_raw = (packet / 'worker.py').read_bytes()
    require(len(healthy_raw) == 14443 and blob(healthy_raw) == 'f96296d864d66c7a50ed77a59451a8fdb1533a64', 'fixed healthy worker source differs')
    healthy_worker = ast.parse(healthy_raw)
    healthy_request = next(n for n in healthy_worker.body if isinstance(n, ast.FunctionDef) and n.name == '_request')
    fixtures, expected, workers, addressed = {}, {}, {}, {}
    for name, (size, digest, worker_file, worker_size, worker_digest, source_bytes) in FIXED.items():
        raw = (packet / 'variants/approvals' / (name + '.json')).read_bytes()
        require(len(raw) == size and blob(raw) == digest, 'independent variant approval fixture differs')
        record = json.loads(raw); fixtures[name] = (record, raw)
        # The positive projection is independently assembled from original42 rows
        # plus the manually selected worker literal, not recipe.approved output.
        rows = deepcopy(baseline['members'][:-1])
        rows.append(dict(module='surface.tools.worker', physical=PREFIX + 'variants/' + worker_file,
            logical='surface/tools/worker.py', package=False, git='33c123088d290a895d00a15b629c1370eeebd871',
            blob=worker_digest, bytes=worker_size))
        require(record['members'] == rows and record['source_bytes'] == source_bytes, 'fixed43 manual source association')
        expected[name] = dict(schema='vive-captured-profile/1', namespaces=['surface', 'surface.tools'],
            entrypoint='surface.tools.worker', members=[dict(module=r['module'], path=r['logical'], package=r['package'], blob=r['blob']) for r in rows])
        worker_raw = (packet / 'variants' / worker_file).read_bytes()
        require(len(worker_raw) == worker_size and blob(worker_raw) == worker_digest, 'fixed variant source differs')
        workers[name] = worker_raw
        addressed.update({r['git'] + ':' + r['physical']: r['blob'] for r in rows})
    boot = baseline['bootstrap']; addressed[boot['git'] + ':' + boot['path']] = boot['blob']
    observed = dict(process=0, encoder=0, capture=0, surface_import=0, member_execution=0, writes=0, network=0)
    checks, git_reads = [], []
    active = False
    def deny(kind):
        def blocked(*unused, **unused_kw):
            observed[kind] += 1
            raise RuntimeError('forbidden pure operation: ' + kind)
        return blocked
    real_import = builtins.__import__
    def imports(name, *rest, **kwargs):
        if name == 'surface' or name.startswith('surface.'):
            return deny('surface_import')(name)
        return real_import(name, *rest, **kwargs)
    def audit(event, values):
        if not active:
            return
        if event in ('subprocess.Popen', 'os.system', 'os.posix_spawn', 'os.exec', 'os.fork'):
            deny('process')()
        if event.startswith('socket.'):
            deny('network')()
        if event == 'open':
            flags = values[2]
            if type(flags) is int and flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND):
                deny('writes')()
        if event in ('os.mkdir', 'os.chmod', 'os.rename', 'os.remove', 'os.rmdir', 'os.link', 'os.symlink'):
            deny('writes')()
        if event == 'exec':
            filename = values[0].co_filename
            if filename != str(recipe_path) and ('/surface/' in filename or filename.startswith('vive-captured://')):
                deny('member_execution')()
    fake_root = Path('/pure-fixed-variant-approval')
    overrides = {}
    def fixed_git(root, *command):
        require(root == fake_root, 'changed mocked Git basis')
        git_reads.append(command)
        if command in overrides:
            return overrides[command]
        if command == ('show', BASE_GIT + ':' + PREFIX + 'approval.json'):
            return baseline_raw
        for name, (_, raw) in fixtures.items():
            if command == ('show', APPROVAL_GIT + ':' + PREFIX + 'variants/approvals/' + name + '.json'):
                return raw
        if len(command) == 2 and command[0] == 'rev-parse' and command[1] in addressed:
            return (addressed[command[1]] + '\n').encode()
        raise ValueError('unselected mocked Git read: ' + repr(command))
    def refuse(label, function, reason):
        try:
            function()
        except ValueError as error:
            require(reason in str(error), 'wrong refusal for ' + label + ': ' + str(error))
        else:
            raise ValueError('accepted ' + label)
        checks.append(label)
    def member(profile, name):
        return next(r for r in profile['members'] if r['module'] == name)
    sys.addaudithook(audit)
    with ExitStack() as stack:
        active = True
        stack.enter_context(patch.object(subprocess, 'Popen', deny('process')))
        stack.enter_context(patch.object(base64, 'b64encode', deny('encoder')))
        stack.enter_context(patch.object(builtins, '__import__', imports))
        spec = importlib.util.spec_from_file_location('_private_variant_recipe', recipe_path)
        recipe = importlib.util.module_from_spec(spec); spec.loader.exec_module(recipe)
        stack.enter_context(patch.object(recipe, 'capture', deny('capture')))
        stack.enter_context(patch.object(recipe, 'git', fixed_git))
        for variant in FIXED:
            record, profile, raw = recipe.approved(fake_root, variant)
            require(record == fixtures[variant][0] and raw == fixtures[variant][1] and profile == expected[variant],
                    'complete independent positive differs')
            recipe.verify_offered_profile(fake_root, variant, deepcopy(expected[variant]))
            compiler = static_closure(profile, workers[variant], policy_raw, closure, all_literal)
            require(len(compiler) == 39, '39 static compiler rows')
            request = next(n for n in ast.parse(workers[variant]).body if isinstance(n, ast.FunctionDef) and n.name == '_request')
            require(ast.dump(request, include_attributes=False) == ast.dump(healthy_request, include_attributes=False),
                    'six-key worker request changed')
            checks.append(variant + '/independent-full-positive-static39-and-request')
            cases = []
            offered = deepcopy(expected[variant]); member(offered, 'surface.tools.worker')['blob'] = baseline['members'][-1]['blob']
            cases.append(('healthy-worker-in-fault-map', offered))
            offered = deepcopy(expected[variant]); member(offered, 'surface.tools.worker')['blob'] = blob(b'"self-consistent unknown worker"\n')
            cases.append(('self-consistent-unknown-map', offered))
            offered = deepcopy(expected[variant]); offered['members'].reverse(); cases.append(('reordered-map', offered))
            offered = deepcopy(expected[variant]); offered['members'].pop(); cases.append(('missing-member', offered))
            offered = deepcopy(expected[variant]); offered['members'][0] = deepcopy(offered['members'][1]); cases.append(('duplicate-member', offered))
            offered = deepcopy(expected[variant]); member(offered, 'surface.compiler.model')['package'] = 0; cases.append(('integer-package', offered))
            offered = deepcopy(expected[variant]); row = member(offered, 'surface.compiler.model'); row.update(package=True, path='surface/compiler/model/__init__.py'); cases.append(('consistent-wrong-package', offered))
            offered = deepcopy(expected[variant]); w, p = member(offered, 'surface.tools.worker'), member(offered, 'surface.tools.profile_data'); w['blob'], p['blob'] = p['blob'], w['blob']; cases.append(('worker-policy-swap', offered))
            offered = deepcopy(expected[variant]); offered['variant'] = variant; cases.append(('new-request-like-profile-selector', offered))
            for label, offered in cases:
                recipe.verify_offered_profile(fake_root, variant, deepcopy(expected[variant]))
                refuse(variant + '/' + label, lambda o=offered: recipe.verify_offered_profile(fake_root, variant, o), 'external-member-approval')
            other = next(name for name in FIXED if name != variant)
            refuse(variant + '/other-approved-variant-profile', lambda: recipe.verify_offered_profile(fake_root, variant, expected[other]), 'external-member-approval')
            command = ('show', APPROVAL_GIT + ':' + PREFIX + 'variants/approvals/' + variant + '.json')
            overrides[command] = fixtures[other][1]
            refuse(variant + '/externally-addressed-approval-swap', lambda: recipe.approved(fake_root, variant), 'fixed external approval object differs')
            overrides.clear()
            for label, change, reason in (
                ('Boolean-member-count', lambda r: r.update(member_count=True), 'member count'),
                ('Boolean-source-byte-count', lambda r: r.update(source_bytes=True), 'byte inventory'),
                ('Boolean-member-byte-count', lambda r: r['members'][0].update(bytes=True), 'member properties'),
                ('changed-baseline-helper', lambda r: r['members'][-2].update(blob='0' * 40), 'changed42'),
                ('wrong-variant-worker-row', lambda r: r['members'][-1].update(blob='0' * 40), 'fixed variant worker'),
                ('old-contract', lambda r: r.update(contract_revision=baseline['contract_revision']), 'profile identity'),
                ('changed-query', lambda r: r['query'].update(artifact_bytes=True), 'bootstrap/query'),
            ):
                damaged = deepcopy(fixtures[variant][0]); change(damaged)
                refuse(variant + '/' + label, lambda r=damaged: recipe._validate_record(r, variant, baseline), reason)
            damaged = deepcopy(expected[variant]); damaged['members'] = [r for r in damaged['members'] if r['module'] != 'surface.compiler.lowering']
            refuse(variant + '/static-lowering-member-omission', lambda: static_closure(damaged, workers[variant], policy_raw, closure, all_literal), 'static compiler closure')
        reads = len(git_reads)
        for value in ('unknown', 'N04', '', True, 0, {}, {'variant': 'N04-absolute-label'}):
            refuse('closed-installation-choice/' + repr(value), lambda v=value: recipe.approved(fake_root, v), 'unknown fixed variant')
        require(len(git_reads) == reads, 'unknown variant performed external reads')
        # Capture is deliberately never invoked. Inspect the prospective branch.
        tree = ast.parse(recipe_path.read_bytes())
        capture = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'capture')
        calls = [n for n in ast.walk(capture) if isinstance(n, ast.Call)]
        at = lambda name: [n.lineno for n in calls if isinstance(n.func, ast.Name) and n.func.id == name]
        encoders = [n.lineno for n in calls if isinstance(n.func, ast.Attribute) and n.func.attr == 'b64encode']
        writers = [n.lineno for n in calls if isinstance(n.func, ast.Attribute) and n.func.attr in ('mkdir', 'write_bytes')]
        require(len(at('approved')) == len(at('verify_offered_profile')) == len(encoders) == 1
                and at('approved')[0] < at('verify_offered_profile')[0] < encoders[0] < min(writers),
                'external record/comparison not before encoding/writes')
        checks.append('prospective-source-order-before-encoder-and-writes')
        active = False
    require(not any(observed.values()), 'forbidden operation attempted')
    require(not any(n == 'surface' or n.startswith('surface.') for n in sys.modules), 'Surface namespace imported')
    report = dict(status='pure-three-variant-recipe-pass', optimization=sys.flags.optimize,
        controls=len(checks), checks=checks, guards=observed, mock_Git_reads=len(git_reads), actual_Git_processes=0,
        variants=list(FIXED), member_count=43, compiler_count=39, source_bytes=[row[-1] for row in FIXED.values()],
        recipe_blob=blob(recipe_path.read_bytes()), source_profile_identities_frozen=False,
        limits='Manual committed data and closed mock Git only; no capture, source encoding, Source/worker/helper execution, staging, query, build, native or model test.')
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print('PASS: ' + str(len(checks)) + ' pure variant-recipe controls; all guards zero')


if __name__ == '__main__':
    main()
