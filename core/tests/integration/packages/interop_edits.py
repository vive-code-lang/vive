"""Replay proposed body edits against the checked package."""
import json

from check import run
from mixed_check import command


def replacements(directory):
    root = directory / 'proposals'
    root.mkdir()
    first = root / 'first.vive'
    source = '''# αβ
places item:u8
fragment Reply()
  let item:u8
  item = 7
  return item
fn narrow() -> n:word
  expand Reply()
fn choose(flag:word) -> out:word
  if flag != 0 return 2
  let x:word
  x = flag
  return x
fn next_amount(x:u8) -> n:word
  let amount:word = word(x)
  amount += 1
  return amount
fn bounds(base:word) -> width:word
  first = base +% 3
  last = base +% 9
  return last -% first
fn visible(flag:word) -> out:word
  saved = flag +% 1
  ready:
  return saved
static table BoundsFields
  first, last
struct Bounds ..BoundsFields:word
struct Window bounds(*):Bounds
private type Row = Window
signature: row:&Row
signature Filter mask:word
fragment CheckMask(v)
  guard v != (0)
namespace sample for Window
fn read row ..Filter -> n:word
  expand CheckMask(mask)
  checked:
  return row.first & mask
fn use_bounds row ..Filter -> n:word = read(..)?
record Slot<T> first:T derive copy forget
fn slot<T>(row:&Slot<T>) -> n:T = row.first
static for name scalar in [tiny u8, big word]
  fn name(r:&Slot<scalar>) -> value:scalar = slot(r)?
'''
    first.write_text(source)
    (root / 'second.vive').write_text('imports first\nplaces item:word\nfn wide() -> n:word\n  expand Reply()\n')
    (root / 'vive.toml').write_text('[package]\nname="app"\nversion="1"\nsources=["first.vive","second.vive"]\n'
                                   '[dependencies]\nstd = { modules = ["slot_pool"] }\n')

    def span(before, after):
        start = source.index(before)
        return dict(file=first.name, start=start, stop=start + len(before), text=after)

    proposed = [span('let item:u8', 'let item'), span('flag != 0', 'flag'), span('return 2', 'return 3'),
                span('flag != 0', '(flag)'), span('  let x:word\n  x = flag', '  x := flag')]
    header = source[source.index('fn read row'):source.index('fn use_bounds')]
    opened = header.replace('read row', 'read row(first)').replace('row.first', 'first')
    proposed.extend([span(header, opened), span(header, opened.replace('row(first)', 'from(first):&Row')),
                     span(header, 'private ' + opened), span(header, opened.replace('..Filter', 'edit mask:word'))])
    slot = 'fn slot<T>(row:&Slot<T>) -> n:T = row.first'
    bound = slot.replace('row:', 'row(first):').replace('row.first', 'first')
    proposed.extend([span(slot, bound), span('fn name', 'fn tiny')])
    proposed.extend([span('β', 'γ'), span('flag != 0', '('), span('fn narrow()', 'fn narrow(')])
    changes = directory / 'changes.json'
    changes.write_text(json.dumps(proposed))
    report = command('inspect', root, directory / 'cache', '--edits', changes)
    # The second expansion binds an unannotated item as word, changing its frame.
    assert report['trials'] == [False, True, False, True, True, True, False, False, False, True, False,
                                None, False, False], report
    assert report['selected'] == [1, 4, 5, 9] and report['joint'], report

    explained = command('inspect', root, directory / 'cache', '--edits', changes, '--explain')
    reasons = explained.pop('reasons')
    assert explained == report
    assert set(reasons) == {str(i) for i, same in enumerate(report['trials']) if not same}
    slot = reasons['0']
    assert (slot['procedure'], slot['file'], slot['line'], slot['column']) == ('wide', 'first.vive', 4, 3)
    assert slot['kind'] == 'locals' and 'item:word' in slot['reason']
    assert reasons['2']['kind'] == 'instruction'
    assert reasons['8']['kind'] == 'header' and 'edit mask:word' in reasons['8']['reason']
    assert reasons['10']['kind'] == 'mapping'
    assert reasons['11']['kind'] == 'unmatched' and reasons['11']['column'] == 4
    for i in ('12', '13'):
        assert reasons[i]['kind'] == 'reader' and 'S_SYNTAX' in reasons[i]['reason']

    bounds = '  first = base +% 3\n  last = base +% 9'
    visible = '  saved = flag +% 1\n  ready:\n  return saved'
    changes.write_text(json.dumps([
        span(bounds, '  first last := base +% 3, base +% 9'),
        span(visible, visible.replace('saved', 'prior')),
        span('bounds(base:word) -> width:word', 'bounds(base:word) -> length:word'),
    ]))
    args = ('inspect', root, directory / 'cache', '--edits', changes)
    assert command(*args)['selected'] == []
    report = command(*args, '--allow-local-renaming')
    assert report['trials'] == [True, False, False] and report['joint'], report

    # Expanding v to mask shifts both proposed spans by three characters.
    changes.write_text(json.dumps([span(' != (0)', ' != 0'), span(' != (0)', ' == 0')]))
    report = command(*args, '--explain')
    assert report['trials'] == [True, False] and report['joint'], report

    # Either edit keeps the increment wide. Together they refuse at 255.
    changes.write_text(json.dumps([span('let amount:word =', 'amount :='), span('word(x)', 'x')]))
    report = command(*args, '--explain')
    assert report['trials'] == [True, True] and report['selected'] == [0, 1], report
    assert not report['joint'] and report['reason'] and not report['reasons'], report


if __name__ == "__main__":
    run(replacements)
