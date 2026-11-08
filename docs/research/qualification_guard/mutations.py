"""Independent fresh enrollment for each N07 mutation and its recovery."""
from contextlib import ExitStack
import mmap
import os
from pathlib import Path
import shutil
import subprocess
from unittest.mock import patch

import guard
from guard import Guard
from inputs import dedicated_checkout, git, placement, read_json, require


def verdict(g):
    try:
        g.run()
    except (ValueError, OSError) as exc:
        return dict(accepted=False, reason=str(exc), git=[x['stdout'] for x in g.git_calls])
    return dict(accepted=True, reason=None, git=[x['stdout'] for x in g.git_calls])


def controller_set(state):
    return {mode: Guard(state, mode) for mode in ('full', 'snapshot')}


def edit(path, stack):
    raw = path.read_bytes()
    stack.callback(path.write_bytes, raw)
    path.write_bytes(bytes([raw[0] ^ 1]) + raw[1:])


def new_file(path, stack):
    missing = [p for p in path.parents if not p.exists()]
    for parent in reversed(missing):
        parent.mkdir()
        stack.callback(parent.rmdir)
    with path.open('xb') as f:
        f.write(b'freshness study\n')
    stack.callback(path.unlink, missing_ok=True)


def switch_alias(path, target):
    old_mask = os.umask(0)
    try:
        temp = path.with_name('guard-fixture-next')
        temp.symlink_to(target)
        os.replace(temp, path)
    finally:
        os.umask(old_mask)


def run_case(state, key, action, expected_status, refusal, extra=None):
    guards = controller_set(state)
    with ExitStack() as cleanup:
        action(cleanup)
        rows = {mode:verdict(g) for mode,g in guards.items()}
        for row in rows.values():
            require(row['git'][-1] == expected_status, f'{key}: status {row}')
            require(row['accepted'] == (refusal is None), f'{key}: verdict {row}')
            if refusal is not None:
                require(refusal in row['reason'], f'{key}: refusal {row}')
        detail = extra() if extra else None
    restored = {mode:verdict(g) for mode,g in controller_set(state).items()}
    require(all(x['accepted'] for x in restored.values()), f'{key}: failed fresh recovery')
    return dict(case=key, observations=rows, diagnostic=detail, recovery=restored)


def mapping_case(state):
    inventory = read_json(state/'inputs.json')
    owner = Path(inventory['external']['build_record']['path'])
    with owner.open('r+b') as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_WRITE) as mapped:
        original = mapped[0]
        mapped[0] = original ^ 1
        mapped[0] = original
        guards = controller_set(state)
        before = guards['full'].code.identity(owner.stat())
        try:
            mapped[0] = original ^ 1
            after = guards['full'].code.identity(owner.stat())
            actual = {mode:verdict(g) for mode,g in guards.items()}
            require(not actual['full']['accepted'], 'live bytes accepted changed mapped owner')
            require(actual['snapshot']['accepted'] == (before == after), 'unexpected metadata verdict')
            try:
                guards['snapshot'].terminal()
            except ValueError as exc:
                terminal_reason = str(exc)
            else:
                raise ValueError('terminal read accepted changed mapped owner')
            live = guard.live_identity
            with patch.object(guard, 'live_identity', lambda code,p: before if p == owner else live(code,p)):
                injected = verdict(guards['snapshot'])
            require(injected['accepted'], 'constant-stamp control did not distinguish live-byte checks')
        finally:
            mapped[0] = original
    recovery = {m:verdict(g) for m,g in controller_set(state).items()}
    require(all(x['accepted'] for x in recovery.values()), 'mapping recovery')
    return dict(case='writable-mapping', identity_before=before, identity_after=after,
                observations=actual, terminal=terminal_reason, injected_constant_stamp=injected, recovery=recovery)


def compare(state):
    data = read_json(state/'inputs.json')
    repo = Path(data['checkout'])
    dedicated_checkout(repo)
    rows = []
    tracked = 'tracked source/index/untracked state changed'
    protected = 'protected bytes/identity changed'
    for inside in (False, True):
        placement(state, data, inside)
        here = []
        for name in ['surface/compiler/authored_sites.py', 'core/std/structural_keys.vive']:
            here.append(run_case(state, name, lambda s:edit(repo/name,s), ' M '+name+'\n', tracked))
        for name in ['surface/compiler/n07_unknown_helper.py', 'core/n07_shadow.h',
                     'docs/research/results/host-source-tools/n07-unlisted.json']:
            here.append(run_case(state, name, lambda s:new_file(repo/name,s), '?? '+name+'\n', tracked))
        name = 'docs/project-brief.txt'
        path = repo/name
        def mm(s):
            original = path.read_bytes()
            s.callback(git, repo, 'reset', '-q', 'HEAD', '--', name)
            s.callback(path.write_bytes, original)
            path.write_bytes(original+b'\n')
            git(repo, 'add', '--', name)
            path.write_bytes(original)
        def diff_head():
            status = subprocess.run(['/usr/bin/git','diff','--quiet','HEAD','--'], cwd=repo).returncode
            require(status == 0, 'expected HEAD-only diff to accept')
            return dict(argv=['/usr/bin/git','diff','--quiet','HEAD','--'], returncode=status)
        here.append(run_case(state, 'MM', mm, 'MM '+name+'\n', tracked, diff_head))
        name = 'surface/compiler/n07_staged_removed.py'
        def ad(s):
            s.callback(git, repo, 'reset', '-q', 'HEAD', '--', name)
            p=repo/name
            new_file(p,s)
            git(repo, 'add', '--', name)
            p.unlink()
        here.append(run_case(state, 'AD', ad, 'AD '+name+'\n', tracked, diff_head))
        p=repo/'surface/__pycache__/n07-shadow.pyc'
        here.append(run_case(state, 'ignored-namespace', lambda s:new_file(p,s), '', 'source namespace/cache changed'))
        p=Path(data['installed'])/'captured_loader.py'
        here.append(run_case(state, 'bootstrap', lambda s:edit(p,s), '', protected))
        p=state/'case/A/providers/B.vive'
        here.append(run_case(state, 'provider-body', lambda s:edit(p,s), '', protected))
        p=state/'case/A/providers/selected.vive'
        def retarget(s):
            s.callback(switch_alias, p, 'A.vive')
            switch_alias(p, 'B.vive')
        here.append(run_case(state, 'equal-provider-retarget', retarget, '', 'healthy alias target/identity changed'))
        p=Path(data['external']['artifact']['path'])
        def replace_elf(s):
            # Only the study's private byte-identical copy is replaced.
            tmp=p.with_name('n07-equal-elf.tmp')
            require(not os.path.lexists(tmp), 'unexpected ELF temporary')
            s.callback(tmp.unlink, missing_ok=True)
            shutil.copy2(p,tmp)
            os.replace(tmp,p)
        here.append(run_case(state, 'equal-elf-new-inode', replace_elf, '', protected))
        p=Path(data['external']['build_record']['path'])
        here.append(run_case(state, 'owner-byte', lambda s:edit(p,s), '', protected))
        p=repo/'core/.lake/build/n07-unselected.olean'
        here.append(run_case(state, 'ignored-unselected-product', lambda s:new_file(p,s), '', None))
        if not inside:
            p=state/'receipts/docs/research/results/host-source-tools/n07-outside.json'
            here.append(run_case(state, 'outside-receipt-only', lambda s:new_file(p,s), '', None))
        here.append(mapping_case(state))
        rows.append(dict(placement='inside' if inside else 'outside', cases=here))
    placement(state, data, False)
    return rows
