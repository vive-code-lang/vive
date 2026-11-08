# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Encode four fixed source maps as data; never load captured members."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import stat
import subprocess
import sys
import types

HERE = 'surface/tests/context/scope-origins/captured/late/'
SELECTION_REVISION = 'a7e6ffbc04989381679a97922c1a4c978e97e2c4'


def need(value, reason):
    if not value:
        raise ValueError(reason)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def pretty(value):
    return json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False,
                      allow_nan=False).encode('utf-8') + b'\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', required=True, type=Path)
    args = parser.parse_args()
    root = args.root.resolve(strict=True)
    reads = []

    def git(*argv):
        allowed = (argv == ('rev-parse', 'HEAD') or
                   argv == ('status', '--porcelain', '--untracked-files=all') or
                   (len(argv) == 2 and argv[0] in ('show', 'rev-parse')))
        need(allowed, 'read-only Git command required')
        result = subprocess.run(['/usr/bin/git', *argv], cwd=root, capture_output=True,
                                check=True, timeout=60)
        need(result.stderr == b'', 'Git diagnostics')
        reads.append(list(argv))
        return result.stdout

    need(type(SELECTION_REVISION) is str and len(SELECTION_REVISION) == 40,
         'Root must bind the known selection commit')
    head = git('rev-parse', 'HEAD').decode('ascii').strip()
    need(git('status', '--porcelain', '--untracked-files=all') == b'', 'clean checkout required')
    selection_raw = git('show', SELECTION_REVISION + ':' + HERE + 'encoding-selection.json')
    need((root / HERE / 'encoding-selection.json').read_bytes() == selection_raw,
         'selected encoding document differs')
    selection = json.loads(selection_raw)
    need(all(selection[name] is False for name in
             ('worker_execution', 'query_execution', 'runtime_approval')), 'encoding only')
    output = Path(selection['output'])
    need(output.is_absolute() and output.parent == output.parent.resolve(strict=True)
         and not output.exists() and not output.is_symlink(), 'fresh canonical output required')
    recipe = selection['recipe']
    source = git('show', recipe['git'] + ':' + recipe['path'])
    need(len(source) == recipe['bytes'] and blob(source) == recipe['blob']
         and (root / recipe['path']).read_bytes() == source, 'selected recipe differs')
    identity_pin = selection['identity_selection']
    identity_raw = git('show', identity_pin['git'] + ':' + identity_pin['path'])
    need(len(identity_raw) == identity_pin['bytes'] and blob(identity_raw) == identity_pin['blob']
         and (root / identity_pin['path']).read_bytes() == identity_raw,
         'selected identity document differs')
    identities = json.loads(identity_raw)['rows']
    need(len(selection['installations']) == len(identities) == 4, 'four fixed selections required')
    for row, expected in zip(selection['installations'], identities):
        need(row == dict(variant=expected['id'], installation=expected['installation_identity'],
                         approval=expected['source_approval'], profile_file=expected['profile_file'],
                         member_count=43, source_bytes=expected['source_bytes']),
             'complete selected identity differs')
    module = types.ModuleType('_vive_selected_late_encoding_recipe')
    module.__file__ = str(root / recipe['path'])
    exec(compile(source, module.__file__, 'exec', dont_inherit=True), module.__dict__)
    def recipe_git(offered_root, *argv):
        need(Path(offered_root) == root, 'recipe root differs')
        return git(*argv)
    module.git = recipe_git
    output.mkdir(mode=0o700)
    report = dict(schema='Root-late-origin-encoding-receipt/1', status='preparing',
                  producer=head, selection_revision=SELECTION_REVISION,
                  recipe=recipe, installations=[], first_failure=None,
                  captured_members_executed=0, workers=0, queries=0)
    try:
        for row in selection['installations']:
            directory, metadata = module.capture(root, row['variant'], output / row['variant'])
            need(metadata['installation'] == row['installation']
                 and metadata['source_bytes'] == row['source_bytes'], 'captured identity differs')
            names = {'profile.json', 'bundle.json', 'manifest.json', 'approval.json', 'captured_loader.py'}
            need({p.name for p in directory.iterdir()} == names, 'exact five-file encoding required')
            bundle = json.loads((directory / 'bundle.json').read_bytes())
            approval_raw = (directory / 'approval.json').read_bytes()
            approval = json.loads(approval_raw)
            need(len(approval_raw) == row['approval']['bytes']
                 and blob(approval_raw) == row['approval']['blob'], 'approval bytes differ')
            profile = (directory / 'profile.json').read_bytes()
            need(len(profile) == row['profile_file']['bytes']
                 and blob(profile) == row['profile_file']['blob'], 'profile bytes differ')
            need(len(bundle['members']) == len(approval['members']) == 43, 'complete source closure required')
            for member, pin in zip(bundle['members'], approval['members']):
                decoded = base64.b64decode(member['source_b64'], validate=True)
                need(member['module'] == pin['module'] and len(decoded) == pin['bytes']
                     and blob(decoded) == pin['blob'], 'encoded member differs from external approval')
            files = []
            for name in sorted(names):
                path = directory / name
                info = path.lstat()
                need(stat.S_ISREG(info.st_mode) and info.st_nlink == 1, 'ordinary owned file required')
                raw = path.read_bytes()
                files.append(dict(name=name, bytes=len(raw), blob=blob(raw), identity=[
                    info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns, info.st_mode]))
            report['installations'].append(dict(variant=row['variant'], installation=row['installation'],
                                                directory=str(directory), files=files))
        need(git('rev-parse', 'HEAD').decode('ascii').strip() == head
             and git('status', '--porcelain', '--untracked-files=all') == b'', 'checkout changed')
        need(not any(name == 'surface' or name.startswith('surface.') for name in sys.modules),
             'captured language module imported')
        report['status'] = 'passed-four-data-encodings'
    except BaseException as error:
        report['status'] = 'failed-data-encoding'
        report['first_failure'] = dict(type=type(error).__name__, message=str(error))
        raise
    finally:
        report['Git_reads'] = reads
        with (output / 'receipt.json').open('xb') as stream:
            stream.write(pretty(report))
    print('PASS: four complete data encodings; no captured member/worker/query execution')


if __name__ == '__main__':
    main()
