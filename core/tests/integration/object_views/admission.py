"""Check disjoint borrows, incompatible layouts and mutable view lifetimes."""
from pathlib import Path
import subprocess
import tempfile

from check import PACKED, VIVE


def loans(check):
    fields = """record Row repr C x:array<u32,2> y:array<u32,2> derive copy forget
fn update(edit a:mutview<u32>, edit b:mutview<u32>)
  a[0] = 3
  b[0] = 4
fn both(edit row:Row)
  update(edit row.x, edit row.y)?
"""
    mixed = fields.replace('a:mutview<u32>', 'a:mutview<array<u32,2>>').replace(
        'a[0] = 3', 'let child:mutview<u32>\n  view.project child a 0 ?\n  child[0] = 3')
    escape = """proc borrow in data:mutbytes child?:bytes@data ok = child err =
  bytes.window child data 0 1 ?
  return ok
end
fn length(edit data:mutbytes) -> n:word
  let child:bytes
  invoke borrow data child ?
  return child.len
"""
    window = '''fn change(edit view:mutbytes)
  view[0] = 9
fn caller(edit data:mutbytes)
  change(edit data[0,1])?
'''
    ambiguous = """record T repr C n:word derive copy forget
fn borrow<R>(data:bytes) -> rows:view<R>@data
  view.open rows data 0 1 ?
fn count<T>(rows:view<T>) -> n:word => rows.len
fn run(data:bytes) -> n:word => count(borrow(data)?)?
"""
    slice_loan = """fn count(data:view<word>) -> n:word => data.len
fn caller(data:slice<word>) -> n:word => count(data)?
"""
    forward = """type Item<T> = Row<T>
record Row<T> repr C amount:T derive copy forget
fn increment(edit rows:mutview<Item<word>>, i:word) -> value:word
  rows[i].amount += 1
  return rows[i].amount
"""
    carrier = ("type Items = Writable<Item<word>>\ntype Writable<T> = mutview<T>\n"
               + forward.replace("mutview<Item<word>>", "Items"))
    array_loan = escape.replace('edit data:mutbytes', 'edit data:array<u8,2>')
    packed = PACKED.read_text()
    for text, accepted in ((fields, True), (escape, True), (window, True), (forward, True), (carrier, True),
                           (packed, True), (packed.replace('2,2', '1,2'), False),
                           (packed.replace('3..5', '2..4'), False),
                           (slice_loan.replace('view<', 'mutview<'), False),
                           (slice_loan.replace('<word>', '<bool>'), False),
                           (ambiguous, False), (ambiguous.replace("count(borrow", "count<T>(borrow"), True),
                           (window.replace('edit data[', 'data['), False),
                           (window.replace('0,1', '0..1'), True),
                           (fields.replace('row.y', 'row.x'), False),
                           (mixed, True), (mixed.replace('row.y', 'row.x'), False),
                           (fields.replace('edit row:Row', 'row:ref<Row>'), False),
                           (fields.replace('y:array<u32', 'y:array<u16'), False),
                           (array_loan, True)):
        check(text, accepted)
    projection = """record Tag repr C code:u8[3] derive copy forget
fn pass(src:view<Tag>):view<Tag>@src => src
fn pick(first:view<Tag>, rows:view<Tag>, i:word):bytes@first|rows
  if i == 0 return rows[0].code
  return pass(first)?[0].code
"""
    check(projection, True)
    check(projection.replace("first:view<Tag>", "first:&Tag"), False)
    views = fields.replace('edit row:Row', 'edit rows:mutview<Row>, i j:word').replace(
        'row.x, edit row.y', 'rows[i].x[..], edit rows[j].y[..]')
    check(views, True)
    check(views.replace('rows[j].y', 'rows[j].x'), False, 'live mutable window')
    shared = views.replace('edit a:mutview', 'a:view').replace(
        'a[0] = 3', 'guard a[0] == 3').replace('edit rows[i].x', 'rows[i].x')
    check(shared, True)
    check(shared.replace('rows[j].y', 'rows[j].x'), False)
    typed = """fn fill(src:view<u32>, edit dst:mutview<u32>)
  dst[0] = src[0]
fn use(edit xs:mutview<u32>)
  fill(xs[..2], edit xs[2..4])?
"""
    check(typed, True)
    check(typed.replace("2..4", "1..4"), False, "cannot prove")
    split = """fn split<T>(edit rows:mutview<T>, cut:word) -> src:view<T>, dst:mutview<T>
  src dst = rows[..cut], rows[cut..]
"""
    check(split, True)
    check(split.replace('rows[cut..]', 'rows[..cut]'), False, 'cannot prove')
    check("""fn first(edit xs:mutview<word>) -> cell:mutview<word>
  return xs[..1]
fn update(edit xs:word[3], i:word)
  cell := first(edit xs[i..])?
  xs[0] = 7
  cell[0] = 9
""", False, 'live mutable window')
    check(array_loan.replace('return child.len', 'data[0] = 7\n  return child[0]'),
          False, 'live mutable window')


def layouts(check):
    def reject(text, *messages):
        check(text, False, *messages)

    check("""record Meter repr C level:u32 derive forget
type Cell = Meter
fn publish(rows:mutview<Cell>, i:word):u32
  item := Meter(42)
  rows[i] = item
  return item.level
""", True)
    reject("""fn use<T>(data:bytes<u16le>, x:T) -> n:word => data[0]
fn test(data:bytes<u16be>) -> n:word => use(data[..1], 0)?
""", 'bytes<u16le>', 'bytes<u16be>')
    reject("""opaque record Position anchored mutbytes<u16le> index:word
fn skip(edit data:mutbytes<u16le>, pos:Position@data)
  `clear`(edit data)?
fn clear(edit data:mutbytes<u16le>)
  data[0] = 0
""", 'live record position')
    reject("""fn overwrite(rows:view<u32>)
  let child:mutview<u32>
  view.open child rows 0 1 ?
  child[0] = 9
""", 'mutable parent')
    reject("""fn copy_first(src:view<u32>, dst:mutview<u32>)
  dst[0] = src[0]
fn overlap(rows:mutview<u32>)
  copy_first(rows, rows)?
""", 'duplicate slot')
    for fields in ('flag:bool', 'value:range<0,7>', 'tag:u8 value:u32'):
        reject(f"""record Row repr C {fields} derive copy forget
fn raw(edit rows:mutview<Row>)
  let dst:mutbytes
  view.project dst rows 0 ?
  dst[0] = 9
""", 'unrestricted fields and no padding')
    # Both integers admit every bit pattern. Their combination can still have padding.
    pair = """import std.byte_views (view_bytes)
record Pair<T> repr C first:T second:u32 derive copy forget
fn raw<T>(rows:view<Pair<T>>) -> data:bytes@rows
  return view_bytes(rows)?
fn size(rows:view<Pair<u32>>) -> n:word
  data := raw(rows)?
  return data.len
"""
    check(pair, True)
    reject(pair.replace('Pair<u32>', 'Pair<u8>'), 'unrestricted fields and no padding')
    reject("""fn conflict(edit a b:mutview<word>, i:word)
  part := if i == 0 then edit a[..2][1..] else edit b[1..]
  b[0] = 3
  part[0] = 9
""", 'live mutable window')
    field = '''record Row repr C tag:u8 history:word[2] derive copy forget
fn history(rows:view<Row>, indices:u8[]) -> cells:view<word>
  return rows[word(indices[0])].history[..]
'''
    check(field, True)
    check("fn exact(a:view<u8>, b:view<word>) -> out:view<word> => b[..]\n", True)
    reject(field.replace('indices:u8[]', 'indices:view<u8>'), 'needs an explicit origin')
    reject('''fn cast(rows:view<word>) -> cells:view<u8>@rows
  view.open cells rows 0 1 ?
''', "requires a child of 'word'")
    reject('''fn borrow(edit rows:mutview<word>) -> item:view<word>@rows
  return rows[..]
fn misuse(edit rows:mutview<word>):word
  item := borrow(edit rows)?
  rows[0] = 1
  return item[0]
''', 'live read span or reference')
    reject('''proc region in data:mutbytes out?:view<u32>@data ok = out err =
  view.open out data 0 1 ?
  return ok
end

fn modify(data:mutbytes) -> out:u32
  let bank:mutview<u32>
  invoke region data bank ?
  return bank[0]
''', 'exact descriptor type')
    reject('''proc invalid in data:mutbytes out?:u32 ok = out err =
  locals view:mutview<u32> child:mutview<u32> n:word
  view.open view data 0 1 ?
  view.project child view 0 ?
  bytes.load n data 0 ?
  view.read out child 0 ?
  return ok
end
''', 'live mutable window')
    for left, right in [('view<f64>', 'view<f64>'), ('view<Padded>', 'view<Padded>'),
                        ('view<range<-1,1>>', 'view<range<-1,1>>'), ('view<u16>', 'view<i16>'),
                        ('i8[]', 'bytes'), ('bytes', 'u16[2]'), ('mutbytes', 'view<Padded>')]:
        reject('record Padded repr C a:u8 b:word derive copy forget\n'
               f'fn different(a:{left}, b:{right}) -> result:word => a != b\n', 'same unrestricted integer type')
    for elem, reason in [('f64', 'not an integer'), ('range<-1,1>', 'unrestricted fields')]:
        reject('fn different<T>(a b:view<T>) -> result:word => a != b\n'
               f'fn test(a b:view<{elem}>) -> result:word => different(a,b)?\n', reason)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / 'views.vive'

        def check(text, accepted, *messages):
            probe.write_text(text)
            proc = subprocess.run([VIVE, 'check', probe], capture_output=True, text=True)
            assert proc.returncode == (0 if accepted else 1), (text, proc.stderr)
            for message in messages:
                assert message in proc.stderr, (text, message, proc.stderr)

        loans(check)
        layouts(check)


if __name__ == '__main__':
    main()
