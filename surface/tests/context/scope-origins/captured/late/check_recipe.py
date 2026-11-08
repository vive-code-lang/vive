# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Closed metadata controls only; never encode, capture or execute a member."""
import argparse
import ast
import base64
import builtins
from contextlib import ExitStack
from copy import deepcopy
import hashlib
import types
import json
import os
from pathlib import Path
import subprocess
import sys
from unittest.mock import patch

PREFIX = 'surface/tests/context/scope-origins/captured/'
BASE_GIT = '29ceb84e8f7352fdcfb1dfd5069b660d1dec589c'
CONTRACT = '48600144e9b8a93262714b1bdd272506c50aeb72'
RECIPE_BLOB = '7b11298a432227a83a6a804bc00845c4c7dede69'
# Independent manual association, not read from recipe.VARIANTS or approved().
# approval Git/bytes/blob, worker Git/file/bytes/blob, complete source bytes.
FIXED = {
 'N06-source-bytes': ('23c9f66b4237e64ac6c9a5e656c83f2f555ab9bb', 16164,
    '2f1c8231835db699b4eeb24241303c20e1f0a5b9',
    '40df5d9847f2d86a39e852ae83b87d438ae4c8e2', 'worker_source_bytes.py', 19256,
    '9758dc771fad17788fb6eacd1cd0cdb157d5be16', 498070),
 'N07-import-retarget': ('ea37915d1f62213984a6351b60bbc68a02293a6b', 16170,
    '1f2749101c30a889f1100f75e1482390ee19a282',
    '47a656d1a7f6f5f807fd916c93ddba37c35b45bc', 'worker_import_retarget.py', 22800,
    '8889adf55f486bfe8a4fab95a7a723018b033cb7', 501614),
 'N09-late-module-loader': ('c99a6667a9d8578034ad5f06dc14fe30e5b75cf7', 16171,
    'af9b60a8ab037a2a7b43f7dedb329febe9f1ea02',
    '297b0ccb19ec32a02346f43b2ea721fc112cc207', 'worker_module_loader.py', 16290,
    '197586c3a4d47df287192f0ac0c7bd2ca5b0a4ba', 495104),
 'N10-late-single-owner': ('824651e44e1d30840dcf0558b7e134f5ab7f5302', 16169,
    '7e248717924d1749e68b3f416e0040775bc92fdd',
    '4930c1cb485cd7a698043c581629aa39b7ff1edc', 'worker_single_owner.py', 16345,
    '5ff295f5002c89433eb5869daea81341eaa2a3c1', 495159),
}


def require(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def fixture(path, size, digest):
    raw = path.read_bytes()
    require(len(raw) == size and blob(raw) == digest, 'independent fixture differs: ' + str(path))
    return raw


def change_profile(profile, changes):
    """Apply only the frozen finite data edits, never executable interventions."""
    result = deepcopy(profile)
    for edit in changes:
        require('scope' not in edit, 'fixed-read edits belong to the mock Git boundary')
        if edit.get('operation') == 'swap':
            require(edit['paths'] == ['/members/0', '/members/1'], 'unexpected frozen swap')
            result['members'][0], result['members'][1] = result['members'][1], result['members'][0]
            continue
        pieces = edit['path'].strip('/').split('/')
        parent = result
        for part in pieces[:-1]:
            parent = parent[int(part)] if type(parent) is list else parent[part]
        key = int(pieces[-1]) if type(parent) is list else pieces[-1]
        operation = edit.get('operation', 'replace')
        if operation == 'remove':
            del parent[key]
        elif operation == 'replace-with-member':
            parent[key] = deepcopy(result['members'][edit['value']])
        else:
            require(operation == 'replace', 'unexpected frozen edit')
            parent[key] = deepcopy(edit['value'])
    return result


def static_closure(profile, worker_raw, policy_raw, closure, all_literal):
    """Inspect source AST and the original literal import graph without imports."""
    roots = set()
    for node in ast.walk(ast.parse(worker_raw)):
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
            reached.add(name)
            pending.extend(edges.get(name, ()))
    expected = {r['module']: r['blob'] for r in closure['compiler']}
    actual = {r['module']: r['blob'] for r in profile['members'] if r['module'].startswith('surface.compiler')}
    require(actual == expected and len(actual) == 39 and len(profile['members']) == 43,
            'static compiler closure differs')
    require({n for n in reached if n.startswith('surface.compiler')} == set(expected),
            'static reachable compiler set differs')
    values = {}
    for node in ast.parse(policy_raw).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if node.targets[0].id in ('COMPILER_OBJECTS', 'QUERY_OBJECTS', 'CAPTURE_MEMBERS'):
                values[node.targets[0].id] = ast.literal_eval(node.value)
    require(values['COMPILER_OBJECTS'] == expected and values['CAPTURE_MEMBERS'] == 43
            and values['QUERY_OBJECTS'] == {r['module']: r['blob'] for r in closure['query_helpers']},
            'literal policy closure differs')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    require(args.output.is_absolute() and not os.path.lexists(args.output),
            'fresh absolute report required')
    sys.dont_write_bytecode = True
    recipe_path = Path(__file__).resolve().with_name('installation.py')
    recipe_raw = fixture(recipe_path, 11014, RECIPE_BLOB)
    packet = args.root / PREFIX
    baseline_raw = fixture(packet / 'approval.json', 15970, '86beba47be8d0527f4b827c1cded92b6558d9323')
    baseline = json.loads(baseline_raw)
    holdouts = json.loads(fixture(packet / 'late/RECIPE-HOLDOUTS.json', 17272,
                                 'a835be2a9ca951fde8fecd147284bb89c5afd71c'))
    unselected_raw = fixture(packet / 'late/recipe-fixtures/unselected-N06-record.json', 13173,
                             '97e95c26b3df7279874c495be9fb3d91758335bc')
    extra = json.loads(fixture(packet / 'late/RECIPE-EXTRA.json', 1433,
                              '7ee22d2ba64ff73affd56f847cafe71556c29423'))
    equal_length_raw = fixture(packet / 'late/recipe-fixtures/equal-length-unselected-N06-record.json',
                               16164, '33b293eac970f24559d05d9bf7b2661ca831804f')
    closure = json.loads(fixture(packet / 'CLOSURE.json', 43127, '4fcc04c3f5c0d284664f1a8667f656bc2ebae9d3'))
    all_literal = json.loads(fixture(packet / 'CLOSURE-ALL-LITERAL.json', 33872, '59579d60d21c426c55fd3e8f9bef7beea946f70d'))
    policy_raw = fixture(packet / 'profile_data.py', 4889, '2209228827127beed386f5f3639a7f333c2b0544')
    healthy_raw = fixture(packet / 'worker.py', 14443, 'f96296d864d66c7a50ed77a59451a8fdb1533a64')
    healthy_request = next(n for n in ast.parse(healthy_raw).body if isinstance(n, ast.FunctionDef) and n.name == '_request')
    expected, records, raw_records, workers, shows, addressed = {}, {}, {}, {}, {}, {}
    for name, (ag, size, digest, wg, worker_file, ws, wb, total) in FIXED.items():
        path = PREFIX + 'late/approvals/' + name + '.json'
        raw = fixture(args.root / path, size, digest)
        record = json.loads(raw)
        rows = deepcopy(baseline['members'][:-1])
        rows.append(dict(module='surface.tools.worker', physical=PREFIX + 'late/' + worker_file,
            logical='surface/tools/worker.py', package=False, git=wg, blob=wb, bytes=ws))
        require(record['members'] == rows and record['source_bytes'] == total
                and record['contract_revision'] == CONTRACT, 'manual source association differs')
        # This literal projection is independent of recipe code and returned data.
        expected[name] = dict(schema='vive-captured-profile/1', namespaces=['surface', 'surface.tools'],
            entrypoint='surface.tools.worker', members=[dict(module=r['module'], path=r['logical'],
            package=r['package'], blob=r['blob']) for r in rows])
        workers[name] = fixture(packet / 'late' / worker_file, ws, wb)
        records[name], raw_records[name] = record, raw
        shows[('show', ag + ':' + path)] = raw
        addressed.update({r['git'] + ':' + r['physical']: r['blob'] for r in rows})
    require(json.loads(unselected_raw) == records['N06-source-bytes'], 'unselected bytes changed parsed fields')
    selected_raw = raw_records['N06-source-bytes']
    require(extra['original_records_unchanged'] == 19
            and extra['record']['id'] == 'equal-length-unselected-record'
            and len(equal_length_raw) == len(selected_raw)
            and json.loads(equal_length_raw) == records['N06-source-bytes']
            and equal_length_raw[:2] == selected_raw[:2]
            and selected_raw[2] == 32 and equal_length_raw[2] == 9
            and equal_length_raw[3:] == selected_raw[3:], 'additive equal-length fixture differs')
    shows[('show', BASE_GIT + ':' + PREFIX + 'approval.json')] = baseline_raw
    boot = baseline['bootstrap']
    addressed[boot['git'] + ':' + boot['path']] = boot['blob']
    require(holdouts['closed_control_ids'] == list(FIXED) and len(holdouts['records']) == 19,
            'frozen holdout membership differs')
    observed = dict(process=0, encoder=0, capture=0, surface_import=0, member_execution=0, writes=0, network=0, premature_projection=0)
    reads, positives, refusals, strict_controls, static_controls = [], [], [], [], []
    additive_refusals, fault_controls = [], []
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
    fake_root, overrides = Path('/pure-fixed-late-approval'), {}
    def fixed_git(root, *command):
        require(root == fake_root, 'changed mocked Git basis')
        reads.append(command)
        if command in overrides:
            return overrides[command]
        if command in shows:
            return shows[command]
        if len(command) == 2 and command[0] == 'rev-parse' and command[1] in addressed:
            return (addressed[command[1]] + '\n').encode('ascii')
        raise ValueError('unselected mocked Git read: ' + repr(command))
    def refuse(label, function, reason, collection):
        try:
            function()
        except ValueError as error:
            require(str(error) == reason, 'wrong refusal for ' + label + ': ' + str(error))
        else:
            raise ValueError('accepted ' + label)
        collection.append(label)
    def positive(name):
        record, profile, raw = recipe.approved(fake_root, name)
        require(record == records[name] and raw == raw_records[name] and profile == expected[name],
                'complete independent positive differs')
        recipe.verify_offered_profile(fake_root, name, deepcopy(expected[name]))
        positives.append(name)
    sys.addaudithook(audit)
    with ExitStack() as stack:
        active = True
        stack.enter_context(patch.object(subprocess, 'Popen', deny('process')))
        stack.enter_context(patch.object(base64, 'b64encode', deny('encoder')))
        stack.enter_context(patch.object(builtins, '__import__', imports))
        recipe = types.ModuleType('_private_late_recipe')
        recipe.__file__ = str(recipe_path)
        exec(compile(recipe_raw, str(recipe_path), 'exec', dont_inherit=True), recipe.__dict__)
        stack.enter_context(patch.object(recipe, 'capture', deny('capture')))
        stack.enter_context(patch.object(recipe, 'git', fixed_git))
        for name in FIXED:
            positive(name)
            static_closure(expected[name], workers[name], policy_raw, closure, all_literal)
            request = next(n for n in ast.parse(workers[name]).body if isinstance(n, ast.FunctionDef) and n.name == '_request')
            require(ast.dump(request, include_attributes=False) == ast.dump(healthy_request, include_attributes=False),
                    'six-key worker request changed')
            static_controls.append(name + '/39-compiler-and-original-request')
        for row in holdouts['records'][4:]:
            name, label = row['control'], row['id']
            base = row['base_candidate']
            positive(base)
            if label in ('approval-record-swap', 'selfconsistent-unselected-record'):
                ag = FIXED[base][0]
                command = ('show', ag + ':' + PREFIX + 'late/approvals/' + base + '.json')
                overrides[command] = raw_records['N07-import-retarget'] if label == 'approval-record-swap' else unselected_raw
                refuse(label, lambda: recipe.approved(fake_root, name), row['expected_reason'], refusals)
                overrides.clear()
            else:
                offered = change_profile(expected[base], row['changes'])
                refuse(label, lambda: recipe.verify_offered_profile(fake_root, name, offered),
                       row['expected_reason'], refusals)
            positive(base)
        require(len(refusals) == 15, 'frozen refusal count differs')
        # Root's additive informed20th case preserves length and parsed content.
        # Correct admission must refuse it before even projecting the profile.
        positive('N06-source-bytes')
        ag = FIXED['N06-source-bytes'][0]
        command = ('show', ag + ':' + PREFIX + 'late/approvals/N06-source-bytes.json')
        overrides[command] = equal_length_raw
        with patch.object(recipe, '_validate_record', deny('premature_projection')):
            refuse(extra['record']['id'], lambda: recipe.approved(fake_root, 'N06-source-bytes'),
                   extra['record']['expected_reason'], additive_refusals)
        # A genuine pure reader fault: omit only blob verification from the
        # otherwise identical _read_approval body. All fake Git/encoder/import
        # guards remain active. It accepts these exact unselected bytes, so the
        # additive refusal above distinguishes this length-only implementation.
        def length_only_read(root, revision, path, size, expected_blob):
            raw = recipe.git(root, 'show', revision + ':' + path)
            recipe.require(type(raw) is bytes and len(raw) == size,
                           'fixed external approval object differs')
            return json.loads(raw), raw
        with patch.object(recipe, '_read_approval', length_only_read):
            record, profile, raw = recipe.approved(fake_root, 'N06-source-bytes')
            require(raw == equal_length_raw and record == records['N06-source-bytes']
                    and profile == expected['N06-source-bytes'], 'length-only fault did not accept exact counterexample')
        fault_controls.append('equal-length-case-distinguishes-omitted-blob-check')
        overrides.clear()
        positive('N06-source-bytes')
        for label, mutate, reason in (
            ('Boolean-member-count', lambda r: r.update(member_count=True), 'wrong external member count'),
            ('Boolean-source-bytes', lambda r: r.update(source_bytes=True), 'external captured byte inventory differs'),
            ('Boolean-member-bytes', lambda r: r['members'][0].update(bytes=True), 'invalid external member properties'),
            ('changed42-helper', lambda r: r['members'][-2].update(blob='0' * 40), 'changed42 baseline members'),
            ('worker-revision-swap', lambda r: r['members'][-1].update(git=FIXED['N07-import-retarget'][3]), 'wrong fixed variant worker'),
            ('old-contract', lambda r: r.update(contract_revision=baseline['contract_revision']), 'wrong external profile identity'),
            ('changed-query', lambda r: r['query'].update(artifact_bytes=True), 'changed baseline bootstrap/query'),
        ):
            damaged = deepcopy(records['N06-source-bytes'])
            mutate(damaged)
            refuse(label, lambda: recipe._validate_record(damaged, 'N06-source-bytes', baseline), reason, strict_controls)
        for label, address, reason in (
            ('addressed-member-mismatch', records['N06-source-bytes']['members'][0]['git'] + ':' + records['N06-source-bytes']['members'][0]['physical'], 'external approval differs from addressed object'),
            ('addressed-bootstrap-mismatch', boot['git'] + ':' + boot['path'], 'external bootstrap differs from addressed object'),
        ):
            overrides[('rev-parse', address)] = b'0000000000000000000000000000000000000000\n'
            refuse(label, lambda: recipe.approved(fake_root, 'N06-source-bytes'), reason, strict_controls)
            overrides.clear()
        for value in ('unknown', '', True, 0, {}, {'variant': 'N06-source-bytes'}):
            before = len(reads)
            refuse('closed-ID/' + repr(value), lambda: recipe.approved(fake_root, value), 'unknown fixed variant', strict_controls)
            require(len(reads) == before, 'unknown choice performed external reads')
        damaged = deepcopy(expected['N06-source-bytes'])
        damaged['members'] = [r for r in damaged['members'] if r['module'] != 'surface.compiler.lowering']
        refuse('static-lowering-omission', lambda: static_closure(damaged, workers['N06-source-bytes'], policy_raw, closure, all_literal),
               'static compiler closure differs', strict_controls)
        # Capture is never called; its source order still places authority and
        # full source/bootstrap reads before any encoder or write.
        tree = ast.parse(recipe_raw)
        capture = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'capture')
        calls = [n for n in ast.walk(capture) if isinstance(n, ast.Call)]
        named = lambda name: [n.lineno for n in calls if isinstance(n.func, ast.Name) and n.func.id == name]
        encoders = [n.lineno for n in calls if isinstance(n.func, ast.Attribute) and n.func.attr == 'b64encode']
        writes = [n.lineno for n in calls if isinstance(n.func, ast.Attribute) and n.func.attr in ('mkdir', 'write_bytes')]
        source_reads = named('git')
        require(len(named('approved')) == len(named('verify_offered_profile')) == len(encoders) == 1
                and named('approved')[0] < named('verify_offered_profile')[0] < min(source_reads)
                and max(source_reads) < encoders[0] < min(writes), 'prospective authority/encoding order differs')
        static_controls.append('prospective-order-no-capture')
        active = False
    require(not any(observed.values()), 'forbidden operation attempted')
    require(not any(n == 'surface' or n.startswith('surface.') for n in sys.modules), 'Surface namespace imported')
    report = dict(status='pure-late-recipe-pass', optimization=sys.flags.optimize,
        frozen_positives=4, frozen_refusals=len(refusals), positive_calls=len(positives),
        additive_refusals=additive_refusals, length_only_fault_controls=fault_controls,
        strict_controls=strict_controls, static_controls=static_controls, refusals=refusals,
        guards=observed, mock_Git_reads=len(reads), actual_Git_processes=0,
        recipe_blob=blob(recipe_raw), source_profile_identities_frozen=False,
        limits='Exact saved data and closed fake Git responses only. No encoding/capture/import of Source, worker or helpers; no query/runtime/N09 known-unapproved-object qualification.')
    with args.output.open('x', encoding='utf-8') as stream:
        stream.write(json.dumps(report, indent=2) + '\n')
    print('PASS: original4 positives/15 refusals +1 additive refusal; length-only fault distinguished; guards zero')


if __name__ == '__main__':
    main()
