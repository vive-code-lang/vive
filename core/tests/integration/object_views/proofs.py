"""Reopen the checked bodies of borrowed windows and indexed accesses."""
import json
from pathlib import Path
import subprocess
import tempfile

from check import CORE, PACKED, SOURCE, VIVE


def report(source, name):
    return json.loads(subprocess.check_output([VIVE, 'coverage', source, name]))['exports'][0]


def prove(source, name, *additional):
    proofs = report(source, name)['proofs']
    for claim in ('sourceFramed', *additional):
        result = proofs[claim]
        assert result['status'] == 'proved', (name, result)
    return proofs


def check_copy_profiles(probe):
    probe.write_text("""pub fn stamp(edit dst:mutbytes, at:word, src:view<u8>):word
  return dst.write(at, src)
pub fn fields(edit dst:mutbytes, src:view<u8>, a b first stop:word)
  for i in first..stop
    dst.u16le[@a +% 2 *% i] = src.u16le[@b +% 2 *% i]
pub fn last_byte(edit dst:mutbytes, src:view<u8>, a b first stop:word):word
  last := 0
  for i in first..stop
    x := src.u8[@a +% i]
    dst.u8[@b +% i] = x
    last = x
  return last
""")
    for name in ('stamp', 'fields', 'last_byte'):
        prove(probe, name, 'renderedWorker', 'renderedExport', 'renderedViews')
    probe.write_text("""import std.byte_copy (byte_copy)
fn save(value:word):word
  using cell := owner.from(value)
  return cell[0]
pub fn publish(src:bytes, edit dst:mutbytes):word
  n := byte_copy(src, dst)
  return save(n)
""")
    row = report(probe, 'publish')
    owner = next(b['procedure'] for b in row['bodies'] if b['instance'] == 'save')
    views = row['proofs']['renderedViews']
    for target in ('speed', 'sizeOrUnoptimized'):
        verdict = views.get('profiles', {}).get(target, views)
        if verdict['status'] == 'unsupported':
            assert verdict['firstUnsupported']['reason'].startswith(owner + ':'), verdict


def prove_indices(probe):
    probe.write_text("""pub fn choose(x y:word):word
  p:&word := if x % 2 != 0 then &x else &y
  return p
""")
    prove(probe, 'choose', 'renderedWorker', 'renderedExport')
    prove(CORE / 'tests/integration/tooling/slices.vive', 'read_word', 'renderedWorker', 'renderedExport')
    probe.write_text("""import std.slice (slice_split_last)

pub fn repeat(xs:word[], i:word) -> v:word
  a := xs[i]
  return a +% xs[i]
pub fn mid(xs:word[], start n i:word) -> v:word
  part := xs[start,n]
  guard i < part.len
  return part[i]
pub fn split_last(xs:word[]) -> item:&word, rest:word[]
  n := xs.len
  guard n != 0
  k := n -% 1
  return &xs[k], xs[..k]
pub fn edge(xs:word[], i:word) -> last value:word
  item rest := slice_split_last(xs)
  guard i < rest.len
  return item, rest[i]
pub fn selected(xs:word[], i:word) -> item:&word
  guard i < xs.len
  return &xs[i]
pub fn picked(xs:word[], i want:word) -> value:word
  guard i < xs.len
  if xs[i] == want
    value = 7
  else
    value = 15
  value +%= i
pub fn called(xs:word[], i want:word) -> result:word
  m := picked(xs, i, want)
  return m +% xs.len
""")
    for name in ('split_last', 'selected'):
        prove(probe, name, 'renderedWorker')
    for name in ('repeat', 'mid', 'edge', 'called'):
        prove(probe, name, 'renderedWorker', 'renderedExport')
    probe.write_text("""import std.word_byte_window (word_byte_window, word_byte_window_words)
pub fn count_words(xs:word[], logical at length:word) -> result:word
  window := word_byte_window(xs logical at length)
  using window
  head words tail := word_byte_window_words(xs window)
  return words.len
""")
    prove(probe, 'count_words', 'renderedWorker', 'renderedExport')
    probe.write_text("""record Row repr C value:word derive copy forget
fn sum_at(a b:view<Row>, i j:word):word => a[i].value +% b[j].value
pub fn pair_rows(rows:view<Row>, n i j:word):word
  part := rows[..n]
  return sum_at(part, part, i, j)
""")
    prove(probe, 'pair_rows', 'renderedWorker', 'renderedExport')
    probe.write_text("""pub fn both(i x n m:word):word
  let row:array<word,2>
  array.fill row x
  values := &row
  return values[i] % n +% values[i] / m
""")
    prove(probe, 'both', 'renderedWorker', 'renderedExport')
    probe.write_text("""pub fn reload(i j x n:word):word
  let values:array<word,2>
  array.fill values x
  a := values[i]
  values[j] = n
  xs := values[..2]
  return a +% xs[j]
fn window(p:&word[2]) -> xs:word[]@p => p[..]
pub fn reopen(i:word):word
  a:word[2] := [7,8]
  b:word[2] := [9,10]
  xs := window(&a)
  other := window(&b)
  first := xs[i]
  a[0] = 13
  ys := window(&a)
  return first +% other[i] +% ys[i]
pub fn read(p:&word,val n:word):word
  n +%= 1
  return word(p) +% n
pub fn reread(n:word):word
  x := n
  r := read(&x,x)
  x +%= 1
  s := read(&x,x)
  return s +% r
pub fn reread_slice(xs:word[], i:word):word
  x := xs[i]
  r := read(&x,x)
  x +%= 1
  s := read(&x,x)
  return s +% r +% xs.len
""")
    prove(probe, 'read', 'renderedWorker', 'renderedExport')
    prove(CORE / 'examples/collect_once.vive', 'collect', 'renderedWorker', 'renderedExport')
    for name in ('reload', 'reopen', 'reread', 'reread_slice'):
        result = prove(probe, name, 'renderedWorker', 'renderedExport')
        methods = result['renderedWorker']['theorems']
        assert 'ViveProofs.Renderer.Objects.Group.Current.referent' in methods
        assert 'ViveProofs.Renderer.Objects.referent' not in methods
    for offset, step, read in (
        ('p', '-%= 1', '@at'),
        ('p *% 2', '-%= 1', '@at'),
        ('48 -% p *% 2', '-%= 1', '@at'),
        ('p +% 0xfffffffffffffffe', '-%= 1', '@at'),
        ('p -% 0x8000000000000000', '-%= 1', '@at'),
        ('p *% 2', '+%= 0x7fffffffffffffff', '@at'),
        ('48 -% p *% 2', '-%= 1', 'at'),
        ('p -% 0x8000000000000000', '+%= 2', 'at'),
        ('p *% 0xffffffffffffffff', '+%= 2', 'at'),
        ('first *% 0x8000000000000001', '+%= 2', 'at'),
    ):
        probe.write_text(f"""pub fn reverse(edit data:mutbytes, first second count:word):word
  p, q, sum := first, second, 0
  for i in ..count
    at := {offset}
    data.u16le[@q] = data.u16be[{read}]
    sum +%= data.u32le[@at]
    p {step}
    q -%= 2
  return sum
""")
        prove(probe, 'reverse', 'renderedViews', 'renderedExport')
    for op in ('/', '%'):
        probe.write_text(f"""pub fn divide(i x n:word):word
  let values:array<word,2>
  array.fill values x
  return values[i] {op} n
""")
        prove(probe, 'divide', 'renderedWorker', 'renderedExport')
    for width, raw in [(32, "n"), (64, "n"), (32, 0x3F800000)]:
        probe.write_text(f"""fn changed<T:float>(p:&T,val x:T):word
  x = -x
  return p.bits ^ x.bits
pub fn sign_mask(n:word):word
  x := f{width}.from_bits({raw})
  return changed(&x,x)
""")
        prove(probe, 'sign_mask', 'renderedWorker', 'renderedExport')
    prove(CORE / 'tests/integration/tooling/forward.vive', 'sampled_float', 'renderedWorker', 'renderedExport')
    probe.write_text("""record Item repr C tag:word derive copy forget
record Row repr C cells:Item[3] derive copy forget
pub fn lookup(i:word):word
  using rows := buffer.init<Row>(1)
  first := Item(11)
  buffer.put(rows, Row([first Item(23) first]))?
  return rows[0].cells[i].tag
""")
    prove(probe, 'lookup', 'renderedWorker', 'renderedExport')
    probe.write_text("""type Mark<I> = u8
fn pick<I>(xs:Mark<I>[], n:I):I => n
pub fn next(n:u8):word
  items:Mark<u8>[2] := [n,n]
  return pick(items,n) +% 1
""")
    prove(probe, 'next', 'renderedWorker', 'renderedExport')
    probe.write_text("""pub fn at(items:u16[], i:word) -> item:&u16 ! rest:u16[]
  on fail fail items
  return &items[i]
""")
    prove(probe, 'at', 'referenceFrame', 'workerSafety', 'renderedObjects')
    probe.write_text("""fn size<T>(data:slice<T>):word => data.len
fn count<T>(edit data:mutview<T>):word => data.len
pub fn width(edit rows:array<array<word,2>,2>, i:word):word
  n := size(rows[i])
  return n +% count(edit rows)
""")
    prove(probe, 'width', 'sourceEvaluation')
    for index in ('next(edit c.at)', 'sqrt(f32(next(edit c.at))).bits'):
        probe.write_text(f"""record Cursor at:word derive copy forget
record Reader rows:slots<cell<word>> cursor:Cursor
fn next(edit n:word) -> i:word
  n += 1
  return 0
pub fn read_one(edit r:Reader) -> value:word
  place c = r.cursor
  return r.rows[c.at][{index}]
""")
        prove(probe, 'read_one')

    probe.write_text("""record Row repr C values:u16[3] derive copy forget
fn column(edit count:word, i:word):word
  count += 1
  return i
fn next(edit n:word, j:word):word => column(edit n, j)
pub fn read_cell(rows:view<Row>, i j:word):word
  n := 0
  on fail return n
  return word(rows[column(edit n, i)].values[next(edit n, j)])
record Page repr C cells:Row[2] derive copy forget
pub fn edit_cell(edit pages:mutview<Page>, i j:word):word
  data := edit pages[..][i].cells[1..][j].values[..]
  data[0] = u16(301)
  return word(data[0])
fn first(edit tags:mutbytes, i:word)
  tags[0] = tags[i]
pub fn copy_tag(edit rows:mutview<u8[2]>, row i:word)
  first(edit rows[row][..], i)
record PackedRow repr C data:u8[9] derive copy forget
type Pairs = bytes<u16be>
pub fn sum_pairs(rows:view<PackedRow>, i:word):word
  total := 0
  for place pair in rows[i].data.Pairs[..]
    total +%= pair
  return total
type Triples = bytes<u24le>
pub fn count_triples(rows:view<u8[8]>, i:word):word => rows[i].Triples.len
pub fn sum_halves(data:bytes, n:word):word
  if data[1] >= 256 return 0
  return (n >>% 1) + (data[0] >>% 1)
pub fn twice(a b:word):word
  values:word[2] := [a,b]
  return values[1] +% values[1]
""")
    prove(probe, 'read_cell', 'sourceOwnership')
    prove(probe, 'edit_cell', 'sourceOwnership')
    prove(probe, 'copy_tag', 'renderedWorker', 'renderedExport')
    prove(probe, 'sum_pairs', 'renderedWorker', 'renderedExport')
    prove(probe, 'count_triples', 'renderedWorker', 'renderedExport')
    halves = prove(probe, 'sum_halves', 'nativeWordDecisions', 'renderedWorker', 'renderedExport')
    assert 'Vive.Compiler.Rendered.ObjectExports.readArtifact' in halves['renderedExport']['theorems']
    prove(probe, 'twice', 'renderedWorker', 'renderedExport')


if __name__ == '__main__':
    words = SOURCE.parents[4] / 'surface/tests/numeric/full-word/candidate.vive'
    prove(words, 'add', 'renderedWorker', 'renderedExport')
    prove(PACKED, 'duplicate')
    for name in ('history_read', 'copy_cell', 'mark_split', 'split_pairs', 'read_pair', 'order_ties'):
        prove(SOURCE, name)
    prefix = SOURCE.parents[1] / 'compatibility/1.0/prefix_sum.vive'
    prove(prefix, 'prefix_sum', 'renderedWorker', 'renderedExport', 'renderedViews')
    toggle = prove(SOURCE.parents[1] / 'typed_lanes/words.vive', 'prefix_toggle')['renderedViews']
    assert toggle.get('profiles', {}).get('sizeOrUnoptimized', toggle)['status'] == 'proved', toggle
    prove('std.adler32', 'adler32_update', 'sourceTraversal', 'renderedWorker', 'renderedViews')
    for name in ('peak_quotient', 'guarded_masks'):
        prove(CORE / 'bench/optimizer/word-narrow/accumulators.vive', name, 'renderedWorker', 'renderedViews')
    for name in ('bits_write', 'bits_write_unary'):
        prove('std.bit_writer', name, 'renderedWorker', 'renderedViews')
    prove('std.bit_reader', 'bits_unary_continue', 'renderedWorker', 'renderedViews')
    both = prove(CORE / 'tests/integration/source_forms/byte_effects.vive', 'run',
                 'renderedExport', 'renderedViews')
    assert 'Vive.Compiler.Rendered.ObjectExports.readArtifact' in both['renderedExport']['theorems']
    assert 'ViveProofs.Renderer.Views.ABI.linked_source_iff' in both['renderedViews']['linked']['theorems']
    prove(SOURCE, 'advance_stamp', 'renderedWorker', 'renderedExport')
    prove(SOURCE, 'lookup_pair', 'renderedWorker', 'renderedExport')
    prove(SOURCE.parents[1] / 'objects/packets.vive', 'copied_array', 'renderedWorker', 'renderedExport')
    prove(SOURCE, 'order_rows', 'renderedWorker', 'renderedExport')
    prove('std.strided_layout', 'byte_layout_axes', 'renderedWorker', 'renderedExport')
    prove('std.strided_range', 'byte_layout_envelope', 'renderedWorker', 'renderedExport')
    prove(SOURCE, 'edit_pairs', 'sourceOwnership')
    prove(SOURCE, 'cut_update', 'sourceOwnership')
    for name in ('cut_store', 'byte_windows', 'field_windows', 'field_choice', 'field_suffix'):
        prove(SOURCE, name, 'sourceOwnership', 'renderedWorker', 'renderedExport')
    window = prove(SOURCE, 'window_method', 'sourceOwnership', 'renderedWorker', 'renderedExport')
    assert 'ViveProofs.Renderer.Objects.referent' in window['renderedWorker']['theorems']
    prove(SOURCE, 'window_fields', 'sourceOwnership')
    prove(SOURCE, 'edit_fields', 'sourceOwnership', 'selectedLink', 'renderedObjects')
    prove(SOURCE, 'cut_width', 'sourceOwnership')
    prove(SOURCE, 'mirror_cut', 'sourceOwnership', 'renderedObjects')
    prove(SOURCE, 'mark_payload', 'isolation', 'renderedWorker', 'renderedExport')
    prove(SOURCE, 'mark_readings', 'renderedWorker', 'renderedExport')
    prove(SOURCE, 'replace_reading', 'renderedWorker', 'renderedExport')
    for name in ('bits_le_append', 'bits_le_finish'):
        prove(CORE / 'std/bit_packer.vive', name, 'renderedWorker')
    for name in ('word_byte_window', 'word_byte_window_get', 'word_byte_window_words'):
        prove(CORE / 'std/word_byte_window.vive', name, 'renderedWorker')
    prove(CORE / 'std/strided_range.vive', 'offset_progression', 'renderedWorker', 'renderedExport')
    conditions = CORE.parent / 'surface/tests/control-flow/direct-conditions/typed.vive'
    prove(conditions, 'partial', 'renderedWorker', 'renderedExport')
    prove(SOURCE, 'copy_entry', 'renderedObjects', 'renderedDestruction')
    for name in ('shift_entries', 'swap_pairs', 'save_history',
                 'fork_fields', 'relay_fields', 'fork_sides', 'fork_edges', 'fork_middle', 'fork_regions'):
        prove(SOURCE, name, 'selectedLink', 'workerSeparation', 'renderedObjects',
              'dispatchEntry', 'interleaving')
    with tempfile.TemporaryDirectory() as tmp:
        prove_indices(Path(tmp) / 'loans.vive')
        check_copy_profiles(Path(tmp) / 'copy.vive')
