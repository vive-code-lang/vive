# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Exercise draft.522 -> draft.523 against a separately installed draft.522 compiler."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile


def run(vive, previous, root):
    project = root / 'client'
    project.mkdir()
    manifest = project / 'vive.toml'
    manifest.write_text('[package]\nname="prices"\nversion="1"\nlanguage="1"\n')
    source = project / 'lib.vive'
    proposal = root / 'review.json'
    edits = root / 'changes.json'
    command = [vive, 'migrate', project, '--previous-sdk', previous, '--from', 'draft.522', '--to', 'draft.523']

    def invoke(*args, status=0):
        proc = subprocess.run([*command, *args], capture_output=True, text=True)
        assert proc.returncode == status, (proc.args, proc.returncode, proc.stdout, proc.stderr)
        return json.loads(proc.stderr if status == 2 else proc.stdout)

    original = ('# café\r\nplaces: word\r\nsignature Pair text view pattern needle\r\n'
                'pub fn price ..Pair -> result => text +% view +% pattern +% needle\r\n').encode()
    source.write_bytes(original)
    report = invoke('--preview')
    assert report['status'] == 'preview' and len(report['spans']) == 1, report
    assert report['spans'][0]['text'] == '`view`' and source.read_bytes() == original
    proposal.write_text(json.dumps(report))
    manifest.write_text(manifest.read_text() + '# moved\n')
    stale = invoke('--proposal', proposal, '--apply', status=2)
    assert 'changed' in stale['message'] and source.read_bytes() == original, stale
    proposal.write_text(json.dumps(invoke()))
    applied = invoke('--proposal', proposal, '--apply')
    assert applied['status'] == 'applied' and source.read_bytes() == original.replace(b' view pattern', b' `view` pattern')
    assert invoke()['spans'] == []

    # Both versions parse. Only an instruction/slot comparison catches the narrower sum.
    body = 'pub fn amount(x:u8):word => word(x) +% 1\n'
    source.write_text(body)
    left = body.index('word(x)')
    span = dict(file='lib.vive', start=left, stop=left + len('word(x) +% 1'), before='word(x) +% 1', text='word(x +% u8(1))')
    edits.write_text(json.dumps([span]))
    changed = invoke('--edits', edits, status=1)
    assert changed['status'] == 'changed' and changed['comparison']['changed_steps'], changed
    assert not changed['comparison']['changed_contracts'] and source.read_text() == body
    proposal.write_text(json.dumps(changed))
    assert invoke('--proposal', proposal, '--apply', status=2)['status'] == 'rejected'
    assert source.read_text() == body
    span['text'] = '(word(x) +% 1)'
    edits.write_text(json.dumps([span]))
    approved = invoke('--edits', edits)
    proposal.write_text(json.dumps(approved))
    assert invoke('--proposal', proposal, '--apply')['status'] == 'applied'
    assert source.read_text() == body.replace(span['before'], span['text'])

    # A suspected sign must not be silently rewritten into either meaning.
    ambiguous = 'pub fn contains(x:i8):bool => x in [5 -2, 9]\n'
    source.write_text(ambiguous)
    problem = invoke(status=2)
    assert 'ambiguous set member' in problem['message'] and source.read_text() == ambiguous, problem
    return dict(status='passed', source=report['source'], target=report['target'],
                previous=report['previous'], compiler=report['compiler'],
                changed_workers=changed['comparison']['changed_workers'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vive', type=Path, required=True)
    parser.add_argument('--previous-sdk', type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(run(args.vive, args.previous_sdk, Path(directory))))
