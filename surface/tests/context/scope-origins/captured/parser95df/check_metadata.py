# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Read the fixed approval and complete Git metadata; never capture source."""
import argparse
import base64
import builtins
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import types

sys.dont_write_bytecode = True
RECIPE = ('surface/tests/context/scope-origins/captured/parser95df/installation.py',
          9699, 'ddd38fd6d02273bb7c0900d947235f6a18b85279')
DATA = 'surface/tests/context/scope-origins/captured/parser95df/recipe-controls/'
APPROVAL = '3137b7300f52f69458f502fbaa36168aa303bb16:surface/tests/context/scope-origins/captured/parser95df/approval.json'


def need(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def main(root, output):
    need(root.is_absolute() and root == root.resolve(strict=True), 'canonical root')
    need(output.is_absolute() and output == output.resolve()
         and output.parent.is_dir() and not output.exists()
         and not output.is_symlink() and not output.is_relative_to(root), 'fresh external output')
    source = (root/RECIPE[0]).read_bytes()
    need((len(source), blob(source)) == RECIPE[1:], 'known reviewed recipe')
    manifest_raw = (root/DATA/'MANIFEST.json').read_bytes()
    need((len(manifest_raw), blob(manifest_raw)) ==
         (3813, '360f59ac6fc2f1f4a01b8cce376a96bd3142f0f7'), 'fixed data manifest')
    fixtures = {}
    for row in json.loads(manifest_raw)['files']:
        raw = (root/DATA/row['path']).read_bytes()
        need((len(raw), blob(raw)) == (row['bytes'], row['blob']), 'fixed data member')
        fixtures[row['path']] = raw
    expected = [(['/usr/bin/git', 'show', APPROVAL], None, fixtures['APPROVAL-ORIGINAL.json']),
                (['/usr/bin/git', 'cat-file', '--batch-check'],
                 fixtures['fixtures/batch44.requests.bin'], fixtures['fixtures/batch44.check.bin'])]
    calls = []
    streams = []
    guards = dict(other_process=0, network=0, source_import=0, encoder=0, capture=0)
    active = [True]
    permitted_process = [False]

    def deny(key):
        guards[key] += 1
        raise RuntimeError('forbidden '+key)

    def audit(event, args):
        if not active[0]:
            return
        if event.startswith('socket.'):
            deny('network')
        if event == 'import' and (args[0] == 'surface' or args[0].startswith('surface.')):
            deny('source_import')
        if event.startswith(('subprocess.', 'os.exec', 'os.spawn')) or event in ('os.system', 'os.fork', 'os.forkpty'):
            if not permitted_process[0]:
                deny('other_process')

    sys.addaudithook(audit)
    module = types.ModuleType('_parser95df_metadata_intake')
    module.__file__ = str(root/RECIPE[0])
    original_run, original_encode = subprocess.run, base64.b64encode
    report = dict(schema='vive-parser95df-read-only-metadata/1', status='running',
                  optimization=sys.flags.optimize, recipe=dict(path=RECIPE[0], bytes=RECIPE[1], blob=RECIPE[2]),
                  calls=calls, guards=guards, member_payload_reads=0, encoding_calls=0,
                  profile_identity_computations=None, first_failure=None)

    def run(argv, **kwargs):
        index = len(calls)
        need(index < len(expected), 'exactly two selected Git reads')
        command, stdin, stdout = expected[index]
        need(argv == command and kwargs == dict(cwd=root, input=stdin, capture_output=True, timeout=60),
             'selected read-only binary Git invocation')
        calls.append(dict(argv=argv, stdin_bytes=len(stdin or b'')))
        permitted_process[0] = True
        try:
            result = original_run(argv, **kwargs)
        finally:
            permitted_process[0] = False
        streams.append((stdin, result.stdout, result.stderr))
        calls[-1].update(returncode=result.returncode, stdout_bytes=len(result.stdout), stderr_bytes=len(result.stderr))
        need(type(result.returncode) is int and result.returncode == 0
             and result.stderr == b'' and result.stdout == stdout, 'literal complete Git response')
        return result

    try:
        exec(compile(source, module.__file__, 'exec', dont_inherit=True), module.__dict__)
        subprocess.run = run
        base64.b64encode = lambda *a, **k: deny('encoder')
        module.capture = lambda *a, **k: deny('capture')
        record, profile, raw = module.approved(root)
        need(raw == fixtures['APPROVAL-ORIGINAL.json']
             and record == json.loads(raw)
             and profile == json.loads(fixtures['EXPECTED-PROFILE.json']), 'complete independent admission products')
        need(len(calls) == 2 and all(value == 0 for value in guards.values()), 'bounded zero-effect metadata intake')
        report['status'] = 'passed-read-only-metadata'
    except BaseException as error:
        report['status'] = 'failed-preserve-first'
        report['first_failure'] = dict(type=type(error).__name__, message=str(error))
    finally:
        active[0] = False
        subprocess.run, base64.b64encode = original_run, original_encode
    need((root/RECIPE[0]).read_bytes() == source, 'recipe unchanged')
    output.mkdir(mode=0o700)
    for index, (stdin, stdout, stderr) in enumerate(streams):
        for name, value in [('stdin', stdin or b''), ('stdout', stdout), ('stderr', stderr)]:
            (output/(str(index)+'.'+name)).write_bytes(value)
    (output/'report.json').write_text(json.dumps(report, sort_keys=True, indent=2)+'\n')
    need(report['status'] == 'passed-read-only-metadata', 'intake failed; preserve first report')
    print(json.dumps(dict(status=report['status'], Git_reads=len(calls), member_payload_reads=0)))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    main(args.root, args.output)
