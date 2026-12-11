"""Exercise field custody, variant identity and validated windows through the public tools."""
import ctypes as c
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
TOOLS = CORE / '.lake/build/bin'
SOURCE = HERE / 'values.vive'
U = c.c_uint64
BYTE = c.c_ubyte


def run(*args):
    return subprocess.check_output(args, text=True)


def rejected(root, name, source, reason):
    path = root / (name + '.vive')
    path.write_text(source)
    result = subprocess.run([TOOLS / 'vive', 'check', path], capture_output=True, text=True)
    assert result.returncode and reason in result.stderr, (name, result.stderr)
    return result.stderr


def native(root, name, *args, source=SOURCE):
    unit = root / (name + '.c')
    lib = root / (name + '.so')
    unit.write_text(run(TOOLS / 'nativeC', 'export', source, name, 'vive_probe'))
    subprocess.run([os.environ.get('CC', 'clang'), '-std=c11', '-O2', '-shared', '-fPIC',
                    '-I', CORE / 'runtime', unit, '-o', lib], check=True)
    fn = c.CDLL(str(lib)).vive_probe
    fn.argtypes, fn.restype = [*args, c.POINTER(U)], c.c_bool
    return fn


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        projected = native(root, 'projected', U)
        discarded = native(root, 'projected_discard', U, U)
        for enabled, expected in [(1, 43), (0, 91)]:
            dest = U(91)
            assert discarded(42, enabled, c.byref(dest)) == bool(enabled) and dest.value == expected
        classified = native(root, 'classified', U)
        for offset, value in ((0, 0), (1, 2), (2, None)):
            dest = U(91)
            assert classified(offset, c.byref(dest)) == (value is not None)
            assert dest.value == (91 if value is None else value)
        held = native(root, 'held', U, U)
        whole = native(root, 'whole_then_field', U)
        borrowed = native(root, 'read_held_field', U)
        window = native(root, 'read_field', c.POINTER(BYTE), c.c_size_t, U)
        sized = native(root, 'read_sized', c.POINTER(BYTE), c.c_size_t, U, U)
        make = native(root, 'staged', U, U)
        release = native(root, 'release_chain', U)
        policy = HERE/'policy.vive'
        distinct = native(root, 'distinct', U, U, source=policy)
        stored_keys = native(root, 'stored_keys', U, U, source=policy)
        copies = HERE/'copy_elements.vive'
        copied = native(root, 'copy_rows', U, source=copies)
        repeated = native(root, 'last_repeated', U, U, source=copies)
        result = U()
        assert repeated(5, 2**64 - 1, c.byref(result)) and result.value == 2**64 - 1
        view = (c.POINTER(BYTE), c.c_size_t)
        assembled = native(root, 'assembled', *view, *view, U)
        prefixes = native(root, 'prefixes', U, U)
        grid = native(root, 'read_grid', U, U, U)
        pick = native(root, 'read_row', U)
        for source, entry in ((SOURCE, 'read_row'), (copies, 'last_repeated')):
            report = json.loads(run(TOOLS / 'vive', 'coverage', source, entry))
            proof = report['exports'][0]['proofs']['sourceFramed']
            assert proof['status'] == 'proved', proof['firstUnsupported']
        for n, expected in ((1, 7), (2, 2)):
            assert pick(n, c.byref(result)) and result.value == expected
            assert json.loads(run(TOOLS / 'vive', 'run', SOURCE, 'read_row', str(n)))['result'] == expected
        for n in (0, 3, 2**64 - 1):
            assert not pick(n, c.byref(result)) and result.value == 2
        for name in ('assembled', 'prefixes', 'read_grid'):
            report = json.loads(run(TOOLS / 'vive', 'coverage', SOURCE, name))
            for claim in ('sourceFramed', 'octetLoans', 'byteOrigins', 'byteAuthority', 'nativeBounds'):
                proof = report['exports'][0]['proofs'][claim]
                assert proof['status'] == 'proved', proof['firstUnsupported']
            loans = report['exports'][0]['proofs']['octetLoans']['theorems']
            assert 'Vive.Core.Reference.OctetLifetime.issueShared' in loans
        for args, expected in (((0, 0, 1), 88), ((0, 1, 1), 5), ((1, 1, 1), 88), ((2, 1, 2), 7)):
            assert grid(*args, c.byref(result)) and result.value == expected
            assert json.loads(run(TOOLS / 'vive', 'run', SOURCE, 'read_grid', *map(str, args)))['result'] == expected
        for args in ((1, 0, 2), (0, 2, 1), (2, 0, 0), (2, 1, 2**64 - 1)):
            assert not grid(*args, c.byref(result)) and result.value == 7
        for n, i, expected in ((0, 1, 42), (3, 0, 13), (3, 1, 7), (4, 1, 13)):
            assert prefixes(n, i, c.byref(result)) and result.value == expected
            assert json.loads(run(TOOLS / 'vive', 'run', SOURCE, 'prefixes', str(n), str(i)))['result'] == expected
        for n, i in ((5, 0), (3, 2)):
            assert not prefixes(n, i, c.byref(result)) and result.value == 13
        left, right = (BYTE * 4)(11), (BYTE * 4)(23)
        for i, expected in enumerate((23, 11)):
            assert assembled(left, 4, right, 4, i, c.byref(result)) and result.value == expected
        for n, m, i in ((3, 4, 0), (4, 3, 0), (4, 4, 2)):
            assert not assembled(left, n, right, m, i, c.byref(result)) and result.value == 11
        assert copied(10,c.byref(result)) and result.value == 34
        assert json.loads(run(TOOLS/'vive','run',HERE/'copy_elements.vive','copy_rows','10'))['result'] == 34
        replace = native(root, 'replace_offset', U)
        for seed, expected in [(0, 17), (9, 18), (1 << 63, 1 << 63)]:
            assert replace(seed, c.byref(result)) and result.value == expected
        for x in [0, 1, 42, 2**64-1]:
            for fn, actuals, expected in [(projected, [x], 3), (whole, [x], x), (borrowed, [x], x),
                                          (held, [0,x], x), (held, [1,x], (x+1) % 2**64)]:
                assert fn(*actuals, c.byref(result)) and result.value == expected
            assert json.loads(run(TOOLS/'vive', 'run', SOURCE, 'held', '1', str(x)))['result'] == (x+1) % 2**64
        data = (BYTE * 8)(*range(8))
        for length in range(9):
            for start in [0, 1, 4, 7, 2**64-1]:
                result.value = 987
                fit = start + 4 <= length
                assert window(data, length, start, c.byref(result)) == fit
                assert result.value == (int.from_bytes(bytes(data[start:start+4]), 'little') if fit else 987)

        for a,b in [(1,17),(1,18),(2**64-1,15)]:
            expected = 1 + ((a & 15) != (b & 15))
            assert distinct(a,b,c.byref(result)) and result.value == expected
            assert json.loads(run(TOOLS/'vive','run',policy,'distinct',str(a),str(b)))['result'] == expected
        for a,b in [(1,1),(1,17)]:
            assert stored_keys(a,b,c.byref(result)) and result.value == 1 + (a != b)
        for start,count in [(0,4),(4,4),(5,4),(0,3),(0,2**64-1)]:
            result.value = 987
            fits = 4 <= count <= 8-start
            assert sized(data,8,start,count,c.byref(result)) == fits
            assert result.value == (int.from_bytes(bytes(data[start:start+4]),'little') if fits else 987)
        assert release(2048,c.byref(result)) and result.value == 2048
        assert json.loads(run(TOOLS/'vive','run',SOURCE,'release_chain','9'))['result'] == 9
        query = native(root, 'query_bin', U)
        for slot, value in [(1, 17), (2, 1)]:
            assert query(slot, c.byref(result)) and result.value == value
        assert make(9,0,c.byref(result)) and result.value == 2
        result.value = 987
        assert not make(9,1,c.byref(result)) and result.value == 987

        copy_only = """record Ticket id:word derive copy
proc grow<T> in rows:buffer<T> ok = err =
  buffer.extend_within rows 0 1 ?
  return ok
end
proc append in rows:buffer<Ticket> ok = err =
  call grow rows ?
  return ok
end
"""
        example = root/'append.vive'
        example.write_text(copy_only)
        run(TOOLS/'vive', 'check', example)
        rejected(root, 'escaped_table', '''
fn leak(src:bytes[]) -> part:bytes[]@src
  let local:bytes[] = [src[0]]
  return local[..]
''', 'must derive from')
        rejected(root, 'edited_row', '''
fn conflict(edit src:mutbytes, row:word) -> :word
  let parts:bytes[] = [src[..4]]
  src.u32le[0] = 7
  cell := parts[row]
  return cell.u32le[0]
''', 'live read span or reference')
        rejected(root, 'overwrite', copy_only.replace('buffer.extend_within rows 0 1',
                 'buffer.copy_within rows 0 1 2'), 'requires explicit transfer or disposal')
        base = SOURCE.read_text()
        rejected(root, 'ended_lender', '''
record Table row:buffer<u8>
fn invalid(edit table:Table) -> :bytes@table
  held := &table
  let view:bytes@held = held.row[..]
  drop(held)
  return view[..]
''', 'cannot end a named lender')
        rejected(root, 'wrong_slice', base.replace('part := if n > 1', 'let part:u16[]@bank = if n > 1'),
                 "must derive from 'bank'")
        rejected(root, 'wrong_local', base.replace('first:bytes = if', 'first:bytes@fallback = if'),
                 "must derive from 'fallback'")
        rejected(root, 'wrong_lender', base.replace('@src|other', '@src'), "must derive from 'src'")
        rejected(root, 'edited_array', base + '''
fn conflict() -> :word
  let src:u8[4] = .(2,3,5,7)
  part := suffix(&src,2)?
  src[1] = 9
  return part[0]
''', 'live read span or reference')
        rejected(root, 'temporary_image', '''
fn invalid(src:&u32[4]) -> :bytes@src
  let words:view<u32> = src[..]
  return words[..]
''', 'must derive from')
        rejected(root, 'temporary_owner', base + '''
fn invalid(src:&u8[4]) -> :bytes@src
  let local:u8[4] = .(2,3,5,7)
  return suffix(&local,2)?
''', 'must derive from')
        rejected(root,'partial',base + '''
proc invalid in pair:Pair left?:owner ok left err pair
  move pair.left left
  drop pair
  return ok
end
''', 'not definitely live')
        rejected(root,'loan',base + '''
proc invalid in p:Point ok p err p
  locals whole:ref<Point> n:word
  ref.local whole p
  set p.x 3
  set n whole.x
  return ok
end
''', 'live loan')
        rejected(root,'duplicate',base + '''
proc invalid in one:Ticket two?:Ticket ok one two err one
  call copy_value<Ticket> one two ?
  return ok
end
''', 'does not permit copying')
        rejected(root,'duty',base + '''
proc invalid in ticket:Ticket ok - err ticket
  add ticket.id ticket.id 1
  fault
end
''', 'has no implicit disposer')
        rejected(root,'owned_projection','''private record Payload item:owner
private record Position anchored word data:Payload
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
fn invalid(src:bytes[], one:bytes) -> :word
  let table:bytes[]@src = [one]
  table.len
''', "must derive from 'src'")
        rejected(root,'origin',base + '''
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
private fn overwrite(edit n)
  n = 1
  return
fn invalid(edit n, src) -> dst
  loan = &src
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
        rejected(root,'window',base + '''
proc invalid in parent:mutbytes output?:word ok = output err =
  locals child:mutbytes
  bytes.window child parent 0 1 ?
  bytes.load output parent 0 ?
  bytes.store child 0 1 ?
  return ok
end
''', 'live mutable window')
    print('Checked field custody, stored alternatives, static permissions and byte windows on native and Reference.')


if __name__ == '__main__':
    main()
