"""Stage the real N07 guard inputs in a disposable linked worktree."""
import base64
import io
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tarfile
import types

HEAD = '80e823ddefce1503fdd08ce86512c66424a52fa6'
ARCHIVE_REV = '024f6d58d2060cc162b623c38ca296cfc50fe370'
CONTROLLER = 'surface/tests/context/scope-origins/captured/n07/healthy/check.py'
HISTORICAL_ROOT = Path('/home/shahzad/~~/vive')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path):
    return json.loads(path.read_bytes())


def save_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


def git(repo, *args, data=None):
    return subprocess.check_output(['/usr/bin/git', *args], cwd=repo, input=data)


def git_objects(repo, rows):
    """Read fixed addressed objects in one Git process. Git supplies their IDs."""
    names = [row['git'] + ':' + row['physical'] for row in rows]
    stream = io.BytesIO(git(repo, 'cat-file', '--batch', data=('\n'.join(names) + '\n').encode()))
    result = []
    for row in rows:
        require(stream.readline().decode().rstrip() == f"{row['blob']} blob {row['bytes']}", row['physical'])
        data = stream.read(row['bytes'])
        require(len(data) == row['bytes'] and stream.read(1) == b'\n', 'short Git object')
        result.append(data)
    return result


def controller(repo):
    code = types.ModuleType('n07_guard_original')
    path = repo / CONTROLLER
    raw = git(repo, 'show', HEAD + ':' + CONTROLLER)
    require(path.read_bytes() == raw, 'changed producer controller')
    exec(compile(raw, str(path), 'exec', dont_inherit=True), code.__dict__)
    return code


def write_input(path, data, mode):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as out:
        try:
            out.write(data)
            os.fchmod(out.fileno(), mode)
        except BaseException:
            path.unlink()
            raise


def stage_receipts(repo, state, archive):
    catalog = read_json(repo/'docs/artifacts/catalog.json')['research'][0]
    directory = Path(catalog['directory'])
    rules = (repo/directory/'.gitignore').read_text().splitlines()
    start = rules.index('# ' + catalog['tag'] + '/' + catalog['asset']) + 1
    members = [directory / name[1:] for name in rules[start:rules.index('# end', start)]]
    require(len(set(members)) == len(members) == 289, 'different optional receipt selection')
    with tarfile.open(archive) as tar:
        files = {m.name: m for m in tar if m.isfile()}
        require(set(files) == {str(n) for n in members} | set(catalog['tracked_members']), 'wrong research archive')
        for name in members:
            require(not os.path.lexists(repo/name), 'optional receipt already present: ' + str(name))
            member = files[str(name)]
            write_input(state/'receipts'/name, tar.extractfile(member).read(), member.mode)
    tree = git(repo, 'ls-tree', '-zr', ARCHIVE_REV, '--', str(directory))
    oids = {os.fsdecode(path): info.split()[2] for row in tree.split(b'\0') if row
            for info, path in [row.split(b'\t', 1)]}
    paths = [str(state/'receipts'/name) for name in members]
    actual = git(repo, 'hash-object', '--no-filters', '--stdin-paths', data=('\n'.join(paths)+'\n').encode()).splitlines()
    require(actual == [oids[str(n)] for n in members], 'archived receipt bytes differ from Git')
    return [dict(path=str(name), bytes=(state/'receipts'/name).stat().st_size,
                 mode=stat.S_IMODE((state/'receipts'/name).stat().st_mode), blob=oids[str(name)].decode())
            for name in members]


def dedicated_checkout(repo):
    require(git(repo, 'rev-parse', 'HEAD').decode().strip() == HEAD and
            git(repo, 'branch', '--show-current') == b'' and (repo/'.git').is_file(),
            'select a dedicated detached linked worktree at the N07 producer')
    require(git(repo, 'status', '--porcelain', '--untracked-files=all') == b'', 'study checkout starts dirty')


def prepare(repo, state, evidence, elf, archive, runtime):
    repo, state, evidence, elf, archive = (p.resolve() for p in (repo, state, evidence, elf, archive))
    dedicated_checkout(repo)
    require(not state.is_relative_to(repo) and not evidence.is_relative_to(repo), 'stage evidence outside the study checkout')
    require(all(row.startswith(b'H ') for row in git(repo, 'ls-files', '-t', '-z').split(b'\0') if row),
            'materialize the complete producer tree')
    state.mkdir(mode=0o700)
    old_mask = os.umask(0o077)
    checkout_files = []
    try:
        code = controller(repo)
        for path, pin in [(evidence/'run/report.json', dict(bytes=33001, blob='cc60e1e534d7a251f5efe3d23812fbb3be20d4fb')),
                          (evidence/'source/execution-selection.json', code.ROOT_SELECTION),
                          (evidence/'installation/approval.json', code.APPROVAL)]:
            code.exact(code.inspect_file(path)[0], pin)
        report = read_json(evidence/'run/report.json')
        selection = read_json(evidence/'source/execution-selection.json')
        require(report['source_revision'] == HEAD and len(report['guards']) == 13, 'unexpected saved run')
        old_case = Path(selection['case_root'])
        old_out = Path(selection['artifacts'])
        install = repo / code.INSTALLED.relative_to(HISTORICAL_ROOT)
        approval = read_json(evidence/'installation/approval.json')
        rows = approval['members']
        require(len(rows) == 43, 'healthy installation needs its original 43 members')
        bundle = dict(schema='vive-captured-bundle/1', members=[
            dict(module=row['module'], source_b64=base64.b64encode(raw).decode('ascii'))
            for row, raw in zip(rows, git_objects(repo, rows))])
        protected = {str(repo/CONTROLLER): dict(blob='b3d8283d3c5b7bdc86e9f7edaf982f9429e2f1c5',
                                                bytes=(repo/CONTROLLER).stat().st_size)}
        protected.update({str(repo/row['path']): row for row in report['inputs']})
        installed = {}
        for name, expected in selection['installation']['files'].items():
            if name == 'bundle.json':
                raw = (json.dumps(bundle, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False) + '\n').encode()
            elif name == 'captured_loader.py':
                raw = (evidence/'source'/name).read_bytes()
            else:
                raw = (evidence/'installation'/name).read_bytes()
            path = install/name
            write_input(path, raw, stat.S_IMODE(expected['identity'][-1]))
            checkout_files.append(path)
            protected[str(path)] = expected
            installed[name] = str(path)
        for row in report['files']:
            original = Path(row['path'])
            if original.is_relative_to(old_case):
                rel = original.relative_to(old_case)
                src, dest = evidence/'case-files'/rel, state/'case'/rel
            else:
                rel = original.relative_to(old_out)
                src, dest = evidence/'run'/rel, state/'run'/rel
            write_input(dest, src.read_bytes(), stat.S_IMODE(row['identity'][-1]))
            protected[str(dest)] = row
        for letter in ('A', 'B'):
            alias = state/'case'/letter/'providers/selected.vive'
            alias.symlink_to(letter+'.vive')
            if stat.S_IMODE(alias.lstat().st_mode) != 0o777:
                alias.chmod(0o777, follow_symlinks=False)
        external = {}
        for key, src in [('artifact', elf), ('build_record', evidence/'source/query-build-record.json')]:
            expected = selection['query'][key]
            dest = repo / Path(expected['path']).relative_to(HISTORICAL_ROOT)
            write_input(dest, src.read_bytes(), stat.S_IMODE(expected['identity'][-1]))
            checkout_files.append(dest)
            external[key] = dict(path=str(dest), bytes=expected['bytes'], blob=expected['blob'])
        historical = selection['interpreter']
        import sys
        logical = Path(historical['invocation'] if runtime == 'producer' else sys.executable)
        target = logical.resolve(strict=True)
        stamp, _ = code.inspect_file(target)
        if runtime == 'producer':
            require(str(target) == historical['canonical'] and logical.is_symlink() and
                    stamp['blob'] == historical['blob'] and stamp['bytes'] == historical['bytes'] and
                    Path(sys.executable) == logical and sys.platform == 'linux' and
                    sys.version_info[:3] == (3, 12, 7), 'producer interpreter association differs')
        external['interpreter'] = dict(path=str(target), bytes=stamp['bytes'], blob=stamp['blob'])
        for path, row in list(protected.items()) + [(v['path'], v) for v in external.values()]:
            code.exact(code.inspect_file(Path(path))[0], row)
        save_json(state/'baseline-report.json', report)
        receipts = stage_receipts(repo, state, archive)
        inventory = dict(checkout=str(repo), producer=HEAD, original_guard_labels=report['guards'],
            protected={p: {k: r[k] for k in ('blob','bytes')} for p,r in protected.items()},
            external=external, runtime=runtime, python_link=str(logical), installed=str(install),
            expected_installation=installed, receipts=receipts, historical_namespace=selection['namespace_blob'],
            external_at_setup=[str(evidence), str(elf), str(archive)],
            git_common=git(repo, 'rev-parse', '--path-format=absolute', '--git-common-dir').decode().strip(),
            git_dir=git(repo, 'rev-parse', '--absolute-git-dir').decode().strip())
        save_json(state/'inputs.json', inventory)
        require(git(repo, 'status', '--porcelain', '--untracked-files=all') == b'', 'setup dirtied the study checkout')
        return inventory
    except BaseException:
        for path in reversed(checkout_files):
            path.unlink()
        raise
    finally:
        os.umask(old_mask)


def placement(state, inventory, inside):
    repo = Path(inventory['checkout'])
    missing_dirs = state/'initially-absent.json'
    if not missing_dirs.exists():
        parents = {p for row in inventory['receipts'] for p in Path(row['path']).parents
                   if p != Path('.') and not (repo/p).exists()}
        save_json(missing_dirs, [str(p) for p in sorted(parents, key=lambda p:(-len(p.parts), str(p)))])
    for row in inventory['receipts']:
        name = Path(row['path'])
        outside, stock = state/'receipts'/name, repo/name
        source, dest = (outside, stock) if inside else (stock, outside)
        if dest.is_file() and not source.exists():
            continue
        require(source.is_file() and not os.path.lexists(dest), 'ambiguous receipt placement: ' + str(name))
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.move(source, dest)
    if not inside:
        for name in read_json(missing_dirs):
            directory = repo/name
            if directory.is_dir() and not any(directory.iterdir()):
                directory.rmdir()
