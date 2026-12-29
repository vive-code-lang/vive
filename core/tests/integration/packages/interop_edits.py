"""Replay proposed body edits against the checked package."""
from contextlib import redirect_stderr
from io import StringIO
import json
import os
import sys
from unittest.mock import patch

from check import ROOT, invoke, run


def replacements(directory):
    root = directory / 'proposals'
    root.mkdir()
    first = root / 'first.vive'
    source = '''# αβ
places item:u8
pub fragment Reply(syntax item)
  let {item}:u8
  item = 7
  return item
pub fn narrow() -> n:word
  expand Reply(item)
pub fn choose(
  flag:word
) -> out:word
  if (flag != 0) return 2
  let x:word
  x = flag
  return x
pub fn next_amount(x:u8) -> n:word
  amount:word := word(x)
  amount += 1
  return amount
pub fn bounds(base:word) -> width:word
  first := base +% 3
  last := base +% 9
  return last -% first
pub fn visible(flag:word) -> out:word
  saved := flag +% 1
  ready:
  return saved
static table BoundsFields
  first, last
record Bounds ..BoundsFields:word derive copy forget
record Window bounds(*):Bounds derive copy forget
type Row = Window
signature: row:&Row
signature Filter mask:word
fragment CheckMask(syntax v)
  guard (0) != v, v != (0)
pub fn read(row, ..Filter) -> n:word
  expand CheckMask(mask)
  checked:
  return row.first & mask
pub fn use_bounds(row, ..Filter) -> n:word => read(..)
namespace lane
  signature: input:&Row
  pub fn read(input, ..Filter):word
    expand CheckMask(mask)
    let x:word
    x = input.first & mask
    return x
record Slot<T> first:T derive copy forget
fn slot<T>(row:&Slot<T>) -> n:T => row.first
static for name scalar in [tiny u8, big word]
  pub fn name(r:&Slot<scalar>) -> value:scalar => slot(r)
pub fn nested(flag:word):word
  if flag != 0
    saved := flag +% 1
    return saved
  return flag
'''
    first.write_text(source)
    (root / 'second.vive').write_text('import first (Reply)\nplaces item:word\npub fn wide() -> n:word\n  expand Reply(item)\n')
    (root / 'vive.toml').write_text('[package]\nlanguage="1"\nname="app"\nversion="1"\nsources=["first.vive","second.vive"]\n')

    def span(before, after, at=0):
        start = source.index(before, at)
        return dict(file=first.name, start=start, stop=start + len(before), text=after)

    annotation = span(':u8', '', source.index('let {item}'))
    proposed = [annotation, span('(flag != 0)', 'flag != 0'), span('return 2', 'return 3'),
                span('(flag != 0)', '((flag != 0))'), span('  let x:word\n  x = flag', '  x := flag')]
    header = source[source.index('pub fn read('):source.index('pub fn use_bounds')]
    opened = header.replace('read(row', 'read(row(first)').replace('row.first', 'first')
    proposed.extend([span(header, opened), span(header, opened.replace('row(first)', 'from(first):&Row')),
                     span(header, opened.removeprefix('pub ')), span(header, opened.replace('..Filter', 'edit mask:word'))])
    slot = 'fn slot<T>(row:&Slot<T>) -> n:T => row.first'
    bound = slot.replace('row:', 'row(first):').replace('row.first', 'first')
    proposed.extend([span(slot, bound), span('fn name', 'fn tiny')])
    proposed.extend([span('β', 'γ'), span('flag != 0', '('), span('pub fn narrow()', 'pub fn narrow(')])
    changes = directory / 'changes.json'
    changes.write_text(json.dumps([span('flag:word', 'flag: word'), span('flag:word', 'other:word')]))
    report = invoke(root, directory / 'cache', 'inspect', '--edits', changes, '--explain')
    assert report['trials'] == [True, False] and report['joint'], report
    assert report['reasons']['1']['kind'] == 'header', report
    changes.write_text(json.dumps(proposed))
    report = invoke(root, directory / 'cache', 'inspect', '--edits', changes)
    # The second expansion binds an unannotated item as word, changing its frame.
    assert report['trials'] == [False, True, False, True, True, True, False, False, False, True, False,
                                None, False, False], report
    assert report['selected'] == [1, 4, 5, 9] and report['joint'], report

    explained = invoke(root, directory / 'cache', 'inspect', '--edits', changes, '--explain')
    reasons = explained.pop('reasons')
    assert explained == report
    assert set(reasons) == {str(i) for i, same in enumerate(report['trials']) if not same}
    slot = reasons['0']
    assert (slot['procedure'], slot['file'], slot['line'], slot['column']) == ('wide', 'first.vive', 4, 13)
    assert slot['kind'] == 'locals' and 'item:word' in slot['reason']
    assert reasons['2']['kind'] == 'instruction'
    assert reasons['8']['kind'] == 'header' and 'edit mask:word' in reasons['8']['reason']
    assert reasons['10']['kind'] == 'mapping'
    assert reasons['11']['kind'] == 'unmatched' and reasons['11']['column'] == 4
    for i in ('12', '13'):
        assert reasons[i]['kind'] == 'reader' and 'S_SYNTAX' in reasons[i]['reason']

    bounds = '  first := base +% 3\n  last := base +% 9'
    nested = '    saved := flag +% 1\n    return saved'
    visible = '  saved := flag +% 1\n  ready:\n  return saved'
    changes.write_text(json.dumps([
        span(bounds, '  first last := base +% 3, base +% 9'),
        span(visible, visible.replace('saved', 'prior')),
        span(nested, nested.replace('saved', 'prior')),
        span('bounds(base:word) -> width:word', 'bounds(base:word) -> length:word'),
    ]))
    args = (root, directory / 'cache', 'inspect', '--edits', changes)
    assert invoke(*args)['selected'] == []
    report = invoke(*args, '--allow-local-renaming')
    assert report['trials'] == [True, False, True, False] and report['joint'], report

    # One edit grows before both supplied names. The other shrinks after them.
    changes.write_text(json.dumps([span('(0) != ', '((0)) != '), span('(0) != ', '((0)) == '),
                                   span(' != (0)', ' != 0'), span(' != (0)', ' == 0')]))
    report = invoke(*args, '--explain')
    assert report['trials'] == [True, False, True, False] and report['joint'], report

    # Either edit keeps the increment wide. Together they refuse at 255.
    changes.write_text(json.dumps([span('amount:word :=', 'amount :='), span('word(x)', 'x')]))
    report = invoke(*args, '--explain')
    assert report['trials'] == [True, True] and report['selected'] == [0, 1], report
    assert not report['joint'] and report['reason'] and not report['reasons'], report
    assert 'proposal' not in report
    rejected = directory / 'rejected.json'
    rejected.write_text(json.dumps(report))
    invoke(root, directory / 'cache', 'inspect', '--proposal', rejected, '--apply', error='successful --edits report')
    assert first.read_text() == source

    header = source[source.index('  pub fn read(input'):source.index('record Slot')]
    opened = header.replace('read(input', 'read(input(first)').replace('input.first', 'first')
    changes.write_text(json.dumps([
        span(header, opened),
        span('read(input, ..Filter):word', 'read(input, ..Filter):u8'),
        span('    let x:word\n    x = input.first & mask', '    x := input.first & mask'),
        span(header, opened.lstrip()),
    ]))
    report = invoke(*args, '--explain')
    assert report['trials'] == [True, False, True, False] and report['joint'], report
    assert report['reasons']['1']['kind'] == 'header', report
    assert report['reasons']['3']['kind'] == 'mapping', report


def handoff(directory):
    root = directory / 'handoff'
    dep = directory / 'supplier'
    root.mkdir()
    dep.mkdir()
    manifest = root / 'vive.toml'
    manifest.write_text('''[package]
language="1"
name="handoff"
version="1"
sources=["first.vive","policy.vive"]
[dependencies]
supplier="../supplier"
[providers]
"policy.vive"="selected.vive"
''')
    (dep / 'vive.toml').write_text('[package]\nlanguage="1"\nname="supplier"\nversion="1"\n')
    supplier = dep / 'lib.vive'
    supplier.write_text('pub fn keep(x:word):word => x\n')
    policy = root / 'policy.vive'
    policy.write_text('# replaced by selected.vive\n')
    provider = root / 'selected.vive'
    provider.write_text('pub fn second(flag:word):word\n  if (flag != 0) return 2\n  return flag\n')
    first = root / 'first.vive'
    source = ('# \u03b1\U0001f680\r\nimport supplier (keep)\r\npub fn first(flag:word):word\r\n'
              '  if (flag != 0) return 2\r\n  let x:word\r\n  x = flag\r\n  return keep(x)\r\n')
    first.write_bytes(source.encode())
    first.chmod(0o640)
    original = {p: p.read_bytes() for p in (first, provider, supplier, policy, manifest)}

    def span(file, before, after):
        start = original[file].decode().index(before)
        return dict(file=file.name, start=start, stop=start + len(before), text=after)

    edits = [span(provider, '(flag != 0)', 'flag != 0'),
             span(first, '  let x:word\r\n  x = flag', '  x := flag'),
             span(first, '(flag != 0)', 'flag != 0'),
             span(first, '(flag != 0)', '((flag != 0))'),
             span(first, 'return 2', 'return 3')]
    raw = directory / 'raw.json'
    saved = directory / 'proposal.json'
    inspect = root, directory / 'cache', 'inspect'
    raw.write_text(json.dumps(edits))
    report = invoke(*inspect, '--edits', raw)
    assert report['joint'] and report['selected'] == [0, 1, 2], report
    spans = report['proposal']['spans']
    assert [row['index'] for row in spans] == [2, 1, 0], report
    assert spans[0]['before'] == '(flag != 0)'
    saved.write_text(json.dumps(report))
    replay = *inspect, '--proposal', saved
    preview = invoke(*replay)
    assert preview['status'] == 'preview' and preview['spans'] == spans
    assert all(p.read_bytes() == data for p, data in original.items())

    for file in (first, provider, policy, supplier, manifest):
        file.write_bytes(original[file] + b'# changed\n')
        invoke(*replay, '--apply', error='stale package edits')
        assert first.read_bytes() == original[first] + (b'# changed\n' if file == first else b'')
        assert provider.read_bytes() == original[provider] + (b'# changed\n' if file == provider else b'')
        file.write_bytes(original[file])

    for field in ('inputs', 'compiler', 'revision'):
        bad = dict(report['proposal'])
        del bad[field]
        saved.write_text(json.dumps(dict(report, proposal=bad)))
        invoke(*replay, '--apply', error='stale package edits')
    for changed in ([dict(spans[0], text='((flag != 0))'), *spans[1:]],
                    [spans[0], spans[0], spans[2]], spans[::-1]):
        saved.write_text(json.dumps(dict(report, proposal=dict(report['proposal'], spans=changed))))
        invoke(*replay, '--apply', error='stale package edits')
    saved.write_text(json.dumps(dict(report, selected=[0, 1, 3])))
    invoke(*replay, '--apply', error='stale package edits')
    for path in ('../supplier/lib.vive', str(first), './first.vive'):
        raw.write_text(json.dumps([dict(edits[2], file=path)]))
        invoke(*inspect, '--edits', raw, error='package-relative source path')
    saved.write_text(json.dumps(report))
    alias = root / 'alias.vive'
    os.link(provider, alias)
    invoke(*replay, '--apply', error='one hard link')
    alias.unlink()
    assert all(p.read_bytes() == data for p, data in original.items())

    # Change an input after the joint check but while replacement files are
    # staged. Neither source may be installed, even the one staged first.
    with patch.object(sys, 'path', [str(ROOT), *sys.path]):
        from core.tools.packages import build, replacements as editor
    stage = editor.edit.stage

    def racing_stage(path, data, info):
        temporary = stage(path, data, info)
        if path == provider:
            supplier.write_bytes(original[supplier] + b'# concurrent change\n')
        return temporary

    args = ['inspect', str(root), '--cache', str(inspect[1]), '--proposal', str(saved), '--apply']
    with patch.object(editor.edit, 'stage', racing_stage), redirect_stderr(StringIO()) as errors:
        assert build.main(args) == 1
    assert 'stale package edits' in errors.getvalue(), errors.getvalue()
    assert supplier.read_bytes() != original[supplier]
    assert first.read_bytes() == original[first] and provider.read_bytes() == original[provider]
    assert not list(root.glob('.*.edit-*'))
    supplier.write_bytes(original[supplier])

    applied = invoke(*replay, '--apply')
    assert applied['status'] == 'applied' and applied['files'] == ['first.vive', 'selected.vive']
    expected = source.replace('(flag != 0)', 'flag != 0').replace('  let x:word\r\n  x = flag', '  x := flag')
    assert first.read_bytes() == expected.encode() and first.stat().st_mode & 0o777 == 0o640
    assert provider.read_bytes() == original[provider].replace(b'(flag != 0)', b'flag != 0')
    assert all(p.read_bytes() == original[p] for p in (policy, supplier, manifest))
    invoke(*replay, '--apply', error='stale package edits')
    invoke(root, directory / 'cache', 'check')


if __name__ == "__main__":
    run(replacements, handoff)
