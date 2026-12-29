# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Exercise draft.522 -> draft.523 against a separately installed draft.522 compiler."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile


def require(condition, evidence):
    if not condition:
        raise AssertionError(evidence)


def run(vive, previous, root):
    # System scratch can be under an alias such as /var on macOS.
    root = root.resolve(strict=True)
    project = root / 'work' / 'client'
    project.mkdir(parents=True)
    manifest = project / 'vive.toml'
    manifest.write_text('[package]\nname="prices"\nversion="1"\nlanguage="1"\n')
    source = project / 'lib.vive'
    proposal = root / 'review.json'
    edits = root / 'changes.json'
    options = ['--previous-sdk', previous, '--from', 'draft.522', '--to', 'draft.523']

    def invoke(*args, path=project, status=0, env=None):
        proc = subprocess.run([vive, 'migrate', path, *options, *args], env=env, capture_output=True, text=True)
        require(proc.returncode == status, (proc.args, proc.returncode, proc.stdout, proc.stderr))
        return json.loads(proc.stderr if status == 2 else proc.stdout)

    original = ('# café\r\nplaces: word\r\nsignature Pair text view pattern needle\r\n'
                'pub fn price ..Pair -> result => text +% view +% pattern +% needle\r\n').encode()
    source.write_bytes(original)
    alias = root / 'alias'
    alias.symlink_to(project.parent, target_is_directory=True)
    indirect = invoke('--preview', path=alias / 'client', status=2)
    require('direct package directory' in indirect['message'] and source.read_bytes() == original, indirect)
    report = invoke('--preview', env=dict(os.environ, TMPDIR=str(alias)))
    require(report['status'] == 'preview' and len(report['spans']) == 1, report)
    require(report['spans'][0]['text'] == '`view`' and source.read_bytes() == original, report['spans'])
    proposal.write_text(json.dumps(report))
    manifest.write_text(manifest.read_text() + '# moved\n')
    stale = invoke('--proposal', proposal, '--apply', status=2)
    require('changed' in stale['message'] and source.read_bytes() == original, stale)
    proposal.write_text(json.dumps(invoke()))
    applied = invoke('--proposal', proposal, '--apply')
    require(applied['status'] == 'applied' and source.read_bytes() == original.replace(
        b' view pattern', b' `view` pattern'), applied)
    repeated = invoke()
    require(repeated['spans'] == [], repeated)

    # Both versions parse. Only an instruction/slot comparison catches the narrower sum.
    body = 'pub fn amount(x:u8):word => word(x) +% 1\n'
    source.write_text(body)
    left = body.index('word(x)')
    span = dict(file='lib.vive', start=left, stop=left + len('word(x) +% 1'), before='word(x) +% 1', text='word(x +% u8(1))')
    edits.write_text(json.dumps([span]))
    changed = invoke('--edits', edits, status=1)
    require(changed['status'] == 'changed' and changed['comparison']['changed_steps'], changed)
    require(not changed['comparison']['changed_contracts'] and source.read_text() == body, changed)
    proposal.write_text(json.dumps(changed))
    blocked = invoke('--proposal', proposal, '--apply', status=2)
    require(blocked['status'] == 'rejected' and source.read_text() == body, blocked)
    span['text'] = '(word(x) +% 1)'
    edits.write_text(json.dumps([span]))
    approved = invoke('--edits', edits)
    proposal.write_text(json.dumps(approved))
    applied = invoke('--proposal', proposal, '--apply')
    require(applied['status'] == 'applied' and source.read_text() == body.replace(span['before'], span['text']), applied)

    # The private bodies and the public generic signature are unchanged.
    # Swapping their registrations changes price<u8>(0) from 2 to 3.
    dispatch = """pub fn price<T>(x:word):word => x
fn cheap(x:word):word => 2
fn steep(x:word):word => 3
bind price<u8> cheap
bind price<u16> steep
"""
    source.write_text(dispatch)
    swaps = []
    for old, new in [('cheap', 'steep'), ('steep', 'cheap')]:
        at = dispatch.rindex(old)
        swaps.append(dict(file='lib.vive', start=at, stop=at + len(old), before=old, text=new))
    edits.write_text(json.dumps(swaps))
    remapped = invoke('--edits', edits, status=1)
    comparison = remapped['comparison']
    require(remapped['status'] == 'changed' and not comparison['changed_contracts'], remapped)
    require('prices@1/lib.vive::price' in comparison['changed_workers'] and source.read_text() == dispatch, remapped)
    # Recheck even a proposal marked as successful by an older tool.
    proposal.write_text(json.dumps(dict(remapped, status='preview')))
    rechecked = invoke('--proposal', proposal, '--apply', status=1)
    require(rechecked['status'] == 'changed' and source.read_text() == dispatch, rechecked)

    # The generic code and type tuple are identical. Substituting the
    # new Cell layout changes price() from 2 to 4.
    layout = ('record Cell n:u16 derive copy forget\n'
              'fn width<T>():word => sizeof<T>()\n'
              'pub fn price():word => width<Cell>()\n')
    source.write_text(layout)
    start = layout.index('u16')
    edits.write_text(json.dumps([dict(file='lib.vive', start=start, stop=start + 3, before='u16', text='u32')]))
    resized = invoke('--edits', edits, '--preview', status=1)
    delta = resized['comparison']
    require(resized['status'] == 'changed' and delta['changed_workers'] == ['prices@1/lib.vive::price'], resized)
    require(not delta['changed_contracts'] and not delta['changed_steps'] and source.read_text() == layout, resized)
    proposal.write_text(json.dumps(dict(resized, status='preview')))
    blocked = invoke('--proposal', proposal, '--apply', status=1)
    require(blocked['status'] == 'changed' and source.read_text() == layout, blocked)

    # A suspected sign must not be silently rewritten into either meaning.
    ambiguous = 'pub fn contains(x:i8):bool => x in [5 -2, 9]\n'
    source.write_text(ambiguous)
    problem = invoke(status=2)
    require('ambiguous set member' in problem['message'] and source.read_text() == ambiguous, problem)
    return dict(status='passed', source=report['source'], target=report['target'],
                previous=report['previous'], compiler=report['compiler'],
                changed_workers=changed['comparison']['changed_workers'],
                remapped_workers=comparison['changed_workers'], layout_workers=delta['changed_workers'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vive', type=Path, required=True)
    parser.add_argument('--previous-sdk', type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(run(args.vive, args.previous_sdk, Path(directory))))
