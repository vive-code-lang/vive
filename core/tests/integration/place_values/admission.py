"""Check field custody and reject escaping loans and overlapping windows."""
from pathlib import Path
import subprocess
import tempfile

from check import SOURCE, VIVE


def rejected(root, name, source, reason):
    path = root / (name + '.vive')
    path.write_text(source)
    result = subprocess.run([VIVE, 'check', path], capture_output=True, text=True)
    assert result.returncode and reason in result.stderr, (name, result.stderr)
    return result.stderr


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        copy_only = """record Ticket id:word derive copy
fn read_ticket(id i:word):word
  tickets:Ticket[] := [.(id)]
  return tickets[i].id
proc grow<T> in rows:buffer<T> ok = err =
  buffer.extend_within rows 0 1 ?
  return ok
end
proc append in rows:buffer<Ticket> ok = err =
  call grow rows ?
  return ok
end
"""
        example = root / 'append.vive'
        example.write_text(copy_only)
        subprocess.check_output([VIVE, 'check', example])
        rejected(root, 'escaped_table', '''
fn leak(src:bytes[]) -> part:bytes[]@src
  local:bytes[] := [src[0]]
  return local[..]
''', 'must derive from')
        rejected(root, 'edited_row', '''
fn conflict(edit src:mutbytes, row:word):word
  parts:bytes[] := [src[..4]]
  src.u32le[0] = 7
  cell := parts[row]
  return cell.u32le[0]
''', 'live read span or reference')
        rejected(root, 'overwrite', copy_only.replace('buffer.extend_within rows 0 1',
                 'buffer.copy_within rows 0 1 2'), 'requires explicit transfer or disposal')
        base = SOURCE.read_text()
        # A byte table leaves the existing u8[] lender unambiguous.
        example = root / "lenders.vive"
        example.write_text('''
fn borrow(src:u8[], rows:bytes[], i:word) -> octets:bytes, row:bytes@rows
  row = rows[i]
  on fail drop(row)
  octets = src[..]
''')
        subprocess.check_output([VIVE, 'check', example])
        rejected(root, 'rebound_row', '''
proc overwrite in src:bytes rows:slice<bytes> i:word ok src rows i err src rows i
  slice.get src rows i ?
  return ok
end
''', 'cannot be rebound')
        rejected(root, 'wrong_row', '''
fn wrong(src other:bytes[], i:word) -> part:bytes@src => other[i]
''', "must derive from 'src'")
        rejected(root, 'edited_selected_row', base + '''
fn conflict(edit src:mutbytes):word
  table:bytes[] := [src[..]]
  part := selected(table, 0)?
  src[0] = 1
  return part[0]
''', 'live read span or reference')
        rejected(root, 'ended_lender', '''
record Table row:buffer<u8>
fn invalid(edit table:Table):bytes@table
  held := &table
  view:bytes@held := held.row[..]
  drop(held)
  return view[..]
''', 'cannot end a named lender')
        rejected(root, 'wrong_slice', base.replace('part := if n > 1', 'part:u16[]@bank := if n > 1'),
                 "must derive from 'bank'")
        rejected(root, 'wrong_local', base.replace('first:bytes := if', 'first:bytes@fallback := if'),
                 "must derive from 'fallback'")
        rejected(root, 'wrong_lender', base.replace('@src|other', '@src'), "must derive from 'src'")
        rejected(root, 'edited_array', base + '''
fn conflict():word
  src:u8[4] := .(2,3,5,7)
  part := suffix(&src,2)?
  src[1] = 9
  return part[0]
''', 'live read span or reference')
        rejected(root, 'temporary_image', '''
fn invalid(src:&u32[4]):bytes@src
  words:view<u32> := src[..]
  return words[..]
''', 'must derive from')
        rejected(root, 'temporary_owner', base + '''
fn invalid(src:&u8[4]):bytes@src
  return suffix([2 3 5 7],2)?
''', 'must derive from')
        rejected(root, 'partial', base + '''
proc invalid in pair:Pair left?:owner ok left err pair
  move pair.left left
  drop pair
  return ok
end
''', 'not definitely live')
        rejected(root, 'loan', base + '''
proc invalid in p:Point ok p err p
  locals whole:ref<Point> n:word
  ref.local whole p
  set p.x 3
  set n whole.x
  return ok
end
''', 'live loan')
        rejected(root, 'duplicate', base + '''
proc invalid in one:Ticket two?:Ticket ok one two err one
  call copy_value<Ticket> one two ?
  return ok
end
''', 'does not permit copying')
        rejected(root, 'duty', base + '''
proc invalid in ticket:Ticket ok - err ticket
  add ticket.id ticket.id 1
  fault
end
''', 'has no implicit disposer')
        rejected(root, 'owned_projection', '''opaque record Payload item:owner
opaque record Position anchored word data:Payload
proc invalid in base:ref<word> result?:ref<owner>@base ok = result err =
  locals temp:Position@base data:Payload item:owner part:ref<Payload>
  owner.from item 77 ?
  pack data item
  pack temp data
  ref.local part temp.data
  ref.local result part.item
  drop temp
  return ok
end
''', 'must derive from')
        rejected(root, 'tableorigin', '''
fn invalid(src:bytes[], one:bytes):word
  table:bytes[]@src := [one]
  return table.len
''', "must derive from 'src'")
        rejected(root, 'origin', base + '''
proc invalid in one:ref<Point> two:ref<Point> choice?:Found@one ok = choice err =
  locals other:ref<word>
  ref.local other two.x
  return choice Present other
end
''', 'must derive from')
        rejected(root, 'livecase', base + '''
proc invalid in owner:Reply<word> out?:word ok out err -
  locals view:ref<Reply<word>> value:ref<word>
  ref.local view owner
  case view Kept value -> hit miss
hit:
  drop owner
  dup out value
  return ok
miss:
  drop owner
  return err
end
''', 'live read span or reference')
        # The first borrow of 'loan' expires. The second still spans the edit call.
        error = rejected(root, 'rebound', """places: word
fn overwrite(edit n)
  n = 1
  return
fn invalid(edit n, src) -> dst
  loan := &src
  ref.word dst loan
  loan = &n
  overwrite(edit n)
  ref.word dst loan
  return
""", "'n' has a live read span or reference")
        assert "rebound.vive:9:" in error and "'loan'" in error, error
        assert "rebound.vive:8" in error and "rebound.vive:6" not in error, error
        rejected(root, 'caseorigin', base + '''
proc invalid in first:ref<Reply<word>> second:ref<Reply<word>> value?:ref<word>@first ok = value err =
  case second Kept value -> hit miss
hit: return ok
miss: return err
end
''', "must derive from 'first'")
        rejected(root, 'ownedpayload', base + '''
proc invalid in view:ref<Reply<word>> value?:word ok = value err =
  case view Kept value -> hit miss
hit: return ok
miss: return err
end
''', 'expected ref<word>, found word')
        rejected(root, 'window', base + '''
proc invalid in parent:mutbytes output?:word ok = output err =
  locals child:mutbytes
  bytes.window child parent 0 1 ?
  bytes.load output parent 0 ?
  bytes.store child 0 1 ?
  return ok
end
''', 'live mutable window')


if __name__ == '__main__':
    main()
