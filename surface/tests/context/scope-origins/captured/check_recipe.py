"""Pure recipe approval-boundary checks; prohibit capture, encoding and workers."""
import argparse
import ast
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
from unittest.mock import patch

APPROVAL_GIT = '29ceb84e8f7352fdcfb1dfd5069b660d1dec589c'
APPROVAL_PATH = 'surface/tests/context/scope-origins/captured/approval.json'
APPROVAL_BLOB = '86beba47be8d0527f4b827c1cded92b6558d9323'


def require(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    recipe_path = Path(__file__).resolve().with_name('installation.py')
    approval_raw = (args.root / APPROVAL_PATH).read_bytes()
    require(blob(approval_raw) == APPROVAL_BLOB, 'fixed independent approval fixture differs')
    approval = json.loads(approval_raw)
    expected = dict(schema='vive-captured-profile/1', namespaces=['surface', 'surface.tools'],
                    entrypoint='surface.tools.worker', members=[
                        dict(module=row['module'], path=row['logical'], package=row['package'], blob=row['blob'])
                        for row in approval['members']])
    require(len(expected['members']) == 43 and approval['source_bytes'] == 493257,
            'independent positive fixture differs')
    observed = dict(popen=0, encoder=0, capture=0, surface_import=0, worker_execution=0)
    git_reads = []

    def deny(kind):
        def blocked(*unused_args, **unused_kwargs):
            observed[kind] += 1
            raise RuntimeError('forbidden test operation: ' + kind)
        return blocked

    real_import = builtins.__import__

    def import_guard(name, *rest, **kwargs):
        if name == 'surface' or name.startswith('surface.'):
            return deny('surface_import')(name)
        return real_import(name, *rest, **kwargs)

    def audit(event, event_args):
        if event == 'subprocess.Popen':
            deny('popen')()
        if event == 'exec':
            filename = event_args[0].co_filename
            if filename != str(recipe_path) and (
                    '/surface/' in filename or filename.startswith('vive-captured://')
                    or filename.endswith(('/worker.py', '/profile_data.py'))):
                deny('worker_execution')(filename)

    addressed = {row['git'] + ':' + row['physical']: row['blob'] for row in approval['members']}
    fake_root = Path('/pure-fixed-approval-fixture')

    def fixed_git(root, *command):
        require(root == fake_root, 'recipe changed mocked Git root')
        git_reads.append(list(command))
        if command == ('show', APPROVAL_GIT + ':' + APPROVAL_PATH):
            return approval_raw
        if len(command) == 2 and command[0] == 'rev-parse' and command[1] in addressed:
            return (addressed[command[1]] + '\n').encode('ascii')
        raise ValueError('unexpected Git read in pre-encoding boundary: ' + repr(command))

    def member(profile, name):
        return next(row for row in profile['members'] if row['module'] == name)

    cases = []
    offered = copy.deepcopy(expected)
    member(offered, 'surface.compiler.model')['package'] = 0
    cases.append(('integer-instead-of-Boolean-package', offered))
    offered = copy.deepcopy(expected)
    row = member(offered, 'surface.compiler.authored_sites')
    row['package'], row['path'] = True, 'surface/compiler/authored_sites/__init__.py'
    cases.append(('wrong-package-with-consistent-logical-path', offered))
    offered = copy.deepcopy(expected)
    member(offered, 'surface.compiler.authored_sites')['blob'] = '7d2713c14c190aab986b9340b53ec8077a9cac11'
    cases.append(('old-authored-sites-member', offered))
    offered = copy.deepcopy(expected)
    unapproved_source = b'"""Self-consistent offered worker; not externally approved."""\n'
    member(offered, 'surface.tools.worker')['blob'] = blob(unapproved_source)
    require(member(offered, 'surface.tools.worker')['blob'] == blob(unapproved_source),
            'unknown offered object must be self-consistent')
    cases.append(('self-consistent-unknown-worker-map', offered))
    offered = copy.deepcopy(expected)
    worker, policy = member(offered, 'surface.tools.worker'), member(offered, 'surface.tools.profile_data')
    worker['blob'], policy['blob'] = policy['blob'], worker['blob']
    cases.append(('worker-policy-source-swap', offered))

    results = []
    sys.addaudithook(audit)
    with ExitStack() as stack:
        stack.enter_context(patch.object(subprocess, 'Popen', deny('popen')))
        stack.enter_context(patch.object(base64, 'b64encode', deny('encoder')))
        stack.enter_context(patch.object(builtins, '__import__', import_guard))
        spec = importlib.util.spec_from_file_location('private_scoped_origin_installation', recipe_path)
        recipe = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(recipe)
        stack.enter_context(patch.object(recipe, 'capture', deny('capture')))
        stack.enter_context(patch.object(recipe, 'git', fixed_git))
        require(recipe.APPROVAL_GIT == APPROVAL_GIT and recipe.APPROVAL_PATH == APPROVAL_PATH,
                'recipe external address differs from independent literal')
        record, profile, raw = recipe.approved(fake_root)
        require(record == approval and profile == expected and raw == approval_raw,
                'complete independent positive projection differs')
        for name, offered in cases:
            recipe.verify_offered_profile(fake_root, copy.deepcopy(expected))
            try:
                recipe.verify_offered_profile(fake_root, offered)
            except ValueError as error:
                require(str(error) == 'external-member-approval', 'wrong boundary refusal: ' + name)
            else:
                raise ValueError('accepted unapproved offered profile: ' + name)
            results.append(dict(case=name, unchanged_positive='pass',
                                negative='refused', reason='external-member-approval'))
    require(not any(observed.values()), 'a forbidden operation was attempted')
    require(not any(name == 'surface' or name.startswith('surface.') for name in sys.modules),
            'a language module entered sys.modules')
    # Inspect, but do not call, the future encoding branch. Its external-map
    # comparison must precede the encoder syntactically in the fixed function.
    tree = ast.parse(recipe_path.read_bytes())
    capture = next(node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == 'capture')
    checks = [node.lineno for node in ast.walk(capture) if isinstance(node, ast.Call)
              and isinstance(node.func, ast.Name) and node.func.id == 'verify_offered_profile']
    encoders = [node.lineno for node in ast.walk(capture) if isinstance(node, ast.Call)
                and isinstance(node.func, ast.Attribute) and node.func.attr == 'b64encode']
    require(len(checks) == len(encoders) == 1 and checks[0] < encoders[0],
            'capture source moved encoding before complete external comparison')
    report = dict(status='pure-approval-boundary-pass', optimization=sys.flags.optimize,
                  approval_git=APPROVAL_GIT, approval_path=APPROVAL_PATH, approval_blob=APPROVAL_BLOB,
                  recipe_blob=blob(recipe_path.read_bytes()), member_count=43, source_bytes=493257,
                  complete_positive_projection='pass', positive_profile_validations=5,
                  negative_profile_validations=5, cases=results,
                  guards=observed, mock_git_reads=len(git_reads), actual_git_processes=0,
                  capture_source_order='external comparison before encoder; AST only',
                  limits='Fixed mock Git metadata; no actual capture/encoding, member/worker imports, query, build, runtime or model test')
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print('PASS: exact positive plus 5 offered-profile refusals; capture/encoding/process/language guards all zero')


if __name__ == '__main__':
    main()
