"""Exercise generics, loans and split output sets across the source boundary."""
import ctypes
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[3]
BIN = CORE / '.lake/build/bin'
SOURCE = Path(__file__).with_suffix('.vive')
CASES = [(0, 7), (32, 2), (225, 13), (15, 2**64 - 15)]


def check_framed(path, name):
    report = subprocess.check_output([BIN/'vive', 'coverage', path, name])
    proof = json.loads(report)['exports'][0]['proofs']['sourceFramed']
    assert proof['status'] == 'proved', proof['firstUnsupported']


def run_cases(path, name, work, cases=CASES):
    unit = work / (name + '.c')
    with unit.open('w') as dest:
        subprocess.run([BIN/'nativeC', 'export', path, name, 'vive_frame_result'], stdout=dest, check=True)
    # dlopen reuses a loaded path when another source exports the same name.
    library = work / f'{path.stem}-{name}.so'
    subprocess.run([os.getenv('CC', 'cc'), '-std=c11', '-shared', '-fPIC', '-I', CORE/'runtime',
                    unit, '-o', library], check=True)
    exported = ctypes.CDLL(str(library)).vive_frame_result
    exported.argtypes = [ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]
    exported.restype = ctypes.c_bool
    for x, expected in cases:
        reference = subprocess.check_output([BIN/'vive', 'run', path, name, str(x)])
        assert json.loads(reference) == {'status': 'ok', 'result': expected}, reference
        value = ctypes.c_uint64(123)
        assert exported(x, ctypes.byref(value)) and value.value == expected, (name, x, value.value)


def emitted_result(work):
    source = work / 'anonymous.vive'
    source.write_text(r"""codes Bias columns amount:f32 label:bytes
  Half 1/2 "half"
  NegativeZero -0.0 "\x00"
static table Steps
  0
  1
private fn next(result:word seed:word=0) -> word
  result_ := seed
  static for step in Steps
    amount := Bias_amount[step]
    result_ ^= amount.bits
  result +% result_
private fn borrow<T>(src:&T) -> &T = &src
fn adjusted(val x:word) -> err:word
  r := borrow(&x)?
  dup value r
  return next(value)?
""")
    physical = work / 'physical.vive'
    subprocess.run([BIN/'surfaceCompiler', 'emit-core-export', source, '--entry', 'adjusted',
                    '--output', physical], check=True)
    bits = 0x3f000000 ^ 0x80000000
    run_cases(physical, 'adjusted', work, [(0, bits), (2**64 - 1, bits - 1)])


def named_exits(work):
    path = work / 'named.vive'
    path.write_text("""defaults word wrapping
private fn read(x, scale=2, bias:u8=1) -> value ! code
  if !x fail 9
  return x * scale + word(bias)
fn named seed -> out
  scale = 3
  if !try read(seed, value: first, code: reason)
    return reason
  read(first, .., value: result, code: reason)?
  return result

struct Meter value:word
private fn Meter_read(edit meter:Meter, n, step=2) -> value ! code
  meter.value += n
  if !n fail 9
  return meter.value * step
fn measured n -> out
  meter := Meter(10)
  if !try meter.read(n, value: first, code: reason)
    return reason
  if try meter.read(.., step: 3, value: second)
    return first + second
  return code
""")
    for name, success in [('named', 28), ('measured', 82)]:
        run_cases(path, name, work, [(0, 9), (4, success)])
        check_framed(path, name)


def qualified_inputs(work):
    path = work / 'groups.vive'
    source = """defaults word wrapping
signature Point x view
private fn score ..left:Point ..right:Point -> total ! code
  if !left.x fail 9
  return 1000 * left.x + 100 * left.view + 10 * right.x + right.view
private fn adjusted ..left:Point ..right:Point =>
  if left.x == 2 return score(..left, ..right, right.x: 7)?
  return score(.., right.x: 3)?
private fn handled ..a:Point ..b:Point =>
  if try score(..a, ..b, right.x: 7, total: n, code: why)
    return n
  return why
fn routed seed => handled(seed, 2, 3, 4)?
fn labels seed -> out
  if !try score(seed, left.view: 2, right.x: 3, right.view: 4, total: n, code: reason)
    return reason
  return n + adjusted(left.x: seed left.view: 2 right.x: 9 right.view: 4)?
"""
    path.write_text(source)
    run_cases(path, 'labels', work, [(0, 9), (1, 2468), (2, 4508)])
    check_framed(path, 'labels')
    run_cases(path, 'routed', work, [(0, 9), (1, 1274), (2, 2274)])
    check_framed(path, 'routed')
    for text, diagnostic in [
        (source.replace('adjusted(left.x:', 'adjusted(x:'), b"missing required input 'left.x'"),
        (source.replace('score(seed, left.view:', 'score(.., left.view:'), b"no visible place 'left.x'"),
    ]:
        path.write_text(text)
        rejected = subprocess.run([BIN/'vive', 'check', path], capture_output=True)
        assert rejected.returncode == 1 and diagnostic in rejected.stderr, rejected.stderr


def typed_inputs(work):
    path = work / 'literals.vive'
    source = """defaults word wrapping
type Tag = u8
private fn decode(x, tag:Tag, unit:f32, ready:bool) -> value
  guard x, ready, unit.bits == 0x40200000
  return x + word(tag)
fn literal seed -> out
  if try decode(seed, 0xff, 2.5, true, result)
    return result
  return 9
"""
    path.write_text(source)
    run_cases(path, 'literal', work, [(0, 9), (4, 259)])
    check_framed(path, 'literal')
    path.write_text(source.replace('0xff', '256'))
    rejected = subprocess.run([BIN/'vive', 'check', path], capture_output=True)
    assert rejected.returncode == 1 and b'outside u8' in rejected.stderr, rejected.stderr
def emitted_method(work):
    source = CORE/'std/tests/sync/flight.vive'
    physical = work/'flight.vive'
    subprocess.run([BIN/'surfaceCompiler', 'emit-core-export', source, '--entry', 'run',
                    '--output', physical], check=True)
    expected = subprocess.check_output([BIN/'vive', 'run', source, 'run', '2'])
    assert subprocess.check_output([BIN/'vive', 'run', physical, 'run', '2']) == expected


def emitted_edit(work):
    physical = work/'edited.vive'
    for source, entry in [(SOURCE.with_name('logical_calls.vive'), 'bump'), (CORE/'std/bit_reader_le.vive', 'bits_ones_le')]:
        subprocess.run([BIN/'surfaceCompiler', 'emit-core-export', source, '--entry', entry,
                        '--output', physical], check=True)
        direct, exported = (subprocess.run([BIN/'nativeC', 'export', p, entry, 'vive_edit'],
                                          capture_output=True) for p in (source, physical))
        if entry == 'bump':
            assert direct.returncode == exported.returncode == 0 and direct.stdout == exported.stdout
        else:
            for result in (direct, exported):
                assert result.returncode and b"passes edit input 'pos' by value" in result.stderr


def shared_inputs(work):
    path = work / 'shared.vive'
    source = """signature edit: item:word
private fn add(view item, view:word) -> total:word
  return item +% view
fn shared(seed:word) -> result:word = add(seed, 2)?
"""
    path.write_text(source)
    run_cases(path, 'shared', work, [(41, 43)])
    check_framed(path, 'shared')
    path.write_text(source.replace('return item +% view', 'item +%= view\n  return item'))
    rejected = subprocess.run([BIN/'vive', 'check', path], capture_output=True)
    assert rejected.returncode == 1 and b'read-only' in rejected.stderr, rejected.stderr


def imported_split(work):
    bridge = work/'bridge.vive'
    bridge.write_text("""import frame_places.vive
places: word
fn select_pair(val x) -> low high ! low
  low high = split(x)?
""")
    frame = work/'consumer.vive'
    frame.write_text("""frame module consumer;
import "bridge.vive";
proc consume(val x:word, out?:word) ok(=,out) err(=) {
  let low:word, high:word;
  invoke select_pair(..) -> both, one;
both:
  return ok(out = high -% low);
one:
  return ok(out = low);
}
""")
    inline = work/'inline.vive'
    inline.write_text("""import consumer.vive
proc observe in val x:word out?:word ok = out err =
  surface frame {
    invoke consume(..) ?;
    return ok;
  }
end
""")
    value = work/'value.vive'
    value.write_text("""import inline.vive
proc apply in val x:word out?:word ok = out err =
  surface {
    return observe(x);
  }
end
""")
    run_cases(value, 'apply', work)
    snapshot = work/'split.vir'
    opt = [BIN/'vive', 'opt']
    subprocess.run([*opt, 'repro', value, 'apply', '--out', snapshot], check=True)
    bridge.unlink()
    obs = subprocess.check_output([*opt, 'replay', snapshot, 'apply', '--emit', 'reference', '--', '0'])
    assert json.loads(obs)['result'] == 7


def refusal_groups(work):
    source = work / 'limits.vive'
    source.write_text("""places: word
places at:word
private fn limits n:word -> count:word ! count:word at tag code:u8
  if n == 0 fail 256 257 255 128
  return n
fn observe_limits n:word -> word
  if try invoke limits(..)
    return count
  return count + at + word(tag +% code)
""")
    run_cases(source, 'observe_limits', work, [(9, 9), (0, 640)])
    source.write_text(source.read_text().replace('! count:word', '! count:u8'))
    refused = subprocess.run([BIN/'vive', 'check', source], capture_output=True)
    assert refused.returncode and b"conflicting failure type for 'count'" in refused.stderr


def returned_group_members(work):
    source = work / 'offers.vive'
    source.write_text("""signature Offer(take box:buffer<word>)
signature Pair(..left:Offer, ..right:Offer)
private fn choose(..pair:Pair, n:word) -> pair.left.box ! pair.right.box
  if !n
    drop(pair.left.box)
    fail
  drop(pair.right.box)
fn pick(n:word) -> size:word
  let first second:buffer<word>
  buffer.init first 7 ?
  if !try buffer.init(second,11)
    drop first
    fail
  if try choose move first move second n
    size = first.capacity
    drop first
  else
    size = second.capacity
    drop second
""")
    run_cases(source, 'pick', work, [(1, 7), (0, 11)])
    source.write_text(source.read_text().replace('take box', 'edit box'))
    rejected = subprocess.run([BIN/'vive', 'check', source], capture_output=True)
    assert rejected.returncode and b"success result 'pair.left.box'" in rejected.stderr


def scoped_modes(work):
    source = work / 'modes.vive'
    source.write_text("""private fn pair(n:word) -> first second:word = n,n
private fn advance(edit dst:word, by:word)
  dst +%= by
fn sum(n:word) -> word
  total = 3
  if n
    invoke pair n edit right ?
    guard edit == right
  advance dst:edit total by:n ?
  return total
""")
    run_cases(source, 'sum', work, [(0, 3), (4, 7)])
    check_framed(source, 'sum')


def input_defaults(work):
    source = work / 'stride.vive'
    source.write_text("""signature Input x:word step:word=7
private fn span ..Input stride:word=2 -> key:word, at width:word = 0, x +% stride, step
fn measure x:word -> word
  code start size = span(x)?
  return code +% start +% size
""")
    run_cases(source, 'measure', work, [(0, 9), (2**64 - 1, 8)])


def named_families(work):
    source = work / 'families.vive'
    source.write_text("""signature Value x:T -> T
private fn echo<T>: Value = x
signature Relay<T> x:T -> T
private fn forward cold: Relay = echo(x)?
fn probe n:word -> word = forward(n)?
""")
    run_cases(source, 'probe', work, [(1, 1), (2**64 - 1, 2**64 - 1)])


def mixed_calls(work):
    path = work/'mixed.vive'
    path.write_text("""module mixed;
domain Word = 0..18446744073709551615;
step(x:Word)->Word { return x +% 1; }
proc twice(val x:word, out?:word) ok(=,out) err(=) {
  let y:word;
  invoke step(x,y) ?;
  return ok(out = y *% 2);
}
pub main(x:Word)->Word { return twice(x); }
""")
    cli = CORE.parent/'surface/vive'
    checked = json.loads(subprocess.check_output([cli,'check',path]))
    assert checked['core_admission'] == 'checked'
    observed = json.loads(subprocess.check_output([cli,'run',path,'--inputs','[19]']))
    assert observed['value'] == 40
    path.write_text(path.read_text().replace('invoke step(x,y) ?;', 'drop(y);'))
    refused = subprocess.run([cli,'check',path], capture_output=True)
    assert refused.returncode and b"y" in refused.stderr


def selector_shadowing(work):
    path = work / 'selector.vive'
    path.write_text("""private record Cell item:word _frame2:word
places: word
fn inspect edit cell:ref<Cell> val code -> result
  if code
    let item:ref<word>
    ref.field item cell item
    ref.word result item
    return
  return 0
fn caller val code -> result
  packed = Cell(7, 99)
  place = &packed
  on fail
    drop packed
    fail
  value = inspect(edit place, code)?
  drop packed
  return value
""")
    run_cases(path, 'caller', work, [(1, 7), (0, 0)])


def packed_words(work):
    path = work / 'lanes.vive'
    source = SOURCE.with_name('packed_words.vive').read_text()
    path.write_text(source)
    cli = CORE.parent/'surface/vive'
    obs = json.loads(subprocess.check_output([cli,'run',path,'--inputs','[255,256]']))
    assert obs == {'status':'ok','value':256}
    path.write_text(source.replace('a,b,8', 'a,b,b'))
    refused = subprocess.run([cli,'check',path], capture_output=True)
    assert refused.returncode and b"width" in refused.stderr


def declared_properties(work):
    path = work / 'fields.vive'
    path.write_text("""places: word
record Pair len capacity paired spare:word
record Box left:Pair
fn obtain(take x:word) -> out:word
  out = move x
fn extend(edit b:Box)
  b.left.len = b.left.len +% b.left.capacity
fn project(take b:Box) -> out:word
  extend(edit b)
  spare = obtain(move b.left.spare)
  return b.left.len
fn entry val n -> out
  b = Box(Pair(n,2,3,9))
  return project(move b)
""")
    run_cases(path, 'entry', work, [(13, 15), (2**64 - 1, 1)])

    provider = work / 'triples.vive'
    provider.write_text("""module triples;
pub struct Point<T> align 8 { x y:T; z:u32; }
signature: self:&Self;
signature Read(self) -> value:word;
pub interface Coordinates { fn sum_xy: Read; }
impl Coordinates for Point<word> { sum_xy = add_xy; }
fn add_xy(p:&Point<word>) -> value:word = p.x +% p.y;
""")
    path.write_text("""import triples.vive
fn total(n:word) -> sum:word
  let row:Point<word> = Point(n, 2, 1)
  return Coordinates.sum_xy(&row)? +% word(row.z)
""")
    run_cases(path, 'total', work, [(13, 16), (2**64 - 1, 2)])

    provider.write_text("""frame module triples;
private mobile record Point<T> derive copy forget { read x read y:T; z:word; }
fn pack(n:word) -> out:Point<word> { return Point(n, 2, 0, 1); }
""")
    client = """import triples.vive
fn read_pair(n:word) -> out:word
  row = pack(n)?
  let rows:Point<word>[1]
  array.fill rows row
  return row.x +% rows[0].x +% row.read +% row.y
"""
    path.write_text(client)
    run_cases(path, 'read_pair', work, [(13, 28)])
    for source in (client.replace('row.y', 'row.z'),
                   client.replace('rows[0].x', 'rows[0].z'),
                   client.replace('  return row.x', '  rows[0].x = 3\n  return row.x')):
        path.write_text(source)
        hidden = subprocess.run([BIN / 'vive', 'check', path], capture_output=True, text=True)
        assert hidden.returncode, source
        if 'row.z' in source:
            assert 'private' in hidden.stderr + hidden.stdout

    provider.write_text("""private mobile record Point<T> read x read y:T z:word derive copy forget
fn pack(n:word) -> out:Point<word> = Point(n, 2, 0, 1)
""")
    path.write_text(client.replace('read_pair', 'read_index'))
    run_cases(path, 'read_index', work, [(13, 28)])


def forwarded_values(work):
    path = work / 'forward.vive'
    path.write_text("""places: word
record Item x:word derive copy forget
fn add_to(edit total, addend, extra)
  total = total +% addend +% extra
fn increment(val x) -> out = x +% 1
fn update(edit total, data:bytes) -> used
  total = total +% data.len
  return data.len
fn combined(val n) -> out
  total = 4
  field = Item(7)
  add_to(.., word(n), field.x)?
  add_to(.., increment(n)? +% 1, 0)?
  let input:bytes
  bytes.window input "xy" 0 2 ?
  update(.., input[1,1], size)?
  return total +% size
""")
    run_cases(path, 'combined', work, [(1, 17), (2**64 - 1, 13)])


def converted_calls(work):
    path = work / 'casts.vive'
    path.write_text("""places: word
private fn emit<T>(take x:T, val n:word) -> y:T ! y
  y = move x
  guard n
private fn read(n) -> out
  x = u32(n)
  return word(emit(move x,n)?)
private fn same(n) -> out ! out
  x = 9
  return word(emit(move x,n)?)
fn converted(val n) -> out
  if try read(n,r)
    return r
  if try same(n,s)
    return 17
  return s
""")
    run_cases(path, 'converted', work, [(0, 9), (2**32 - 1, 2**32 - 1), (2**32, 17)])


def edit_origins(work):
    provider = work / 'counter.vive'
    provider.write_text('fn bump(edit cursor:word) -> next:word\n'
                        '  cursor = cursor +% 1\n'
                        '  return cursor\n'
                        'fn update(counts:mutbytes) -> status:word\n'
                        '  counts[0] = 1\n'
                        '  return 0\n')
    client = work / 'client.vive'
    source = 'import counter.vive\nfn entry(start:word) -> out:word\n'

    def refusal(body):
        client.write_text(source + body)
        result = subprocess.run([BIN/'vive', 'check', client], capture_output=True, text=True)
        assert result.returncode == 1, result
        return result.stderr

    message = refusal('  return bump(start)\n')
    assert 'client.vive:3:15' in message and 'counter.vive:1:' in message, message
    assert 'edit cursor' in message and 'edit start' in message and 'val start' in message, message
    # Physical forwarding has no argument marker. The checked graph supplies the write site.
    message = refusal('  invoke bump(start, out) ?\n  return out\n')
    assert 'counter.vive:2' in message and 'edit start' in message, message

    client.write_text(source.replace('(start:', '(val start:') + '  return bump(edit start)\n')
    result = subprocess.check_output([BIN/'vive', 'run', client, 'entry', '41'])
    assert json.loads(result) == {'status': 'ok', 'result': 42}

    source = 'import counter.vive\nfn entry(counters:mutbytes) -> out:word\n'
    message = refusal('  return update(edit counters)\n')
    assert 'counts:mutbytes' in message and "Remove 'edit'" in message, message

    source = ('import counter.vive\nrecord Pair left:word right:word\n'
              'private fn inspect(src:ref<word>, ignored:word) -> out:word\n  ref.word(out, src)\n'
              'fn entry(edit p:Pair) -> out:word\n')
    client.write_text(source + '  return inspect(&p.left, bump(edit p.right)?)?\n')
    subprocess.run([BIN/'vive', 'check', client], check=True, capture_output=True)
    message = refusal('  place cursor = p.left\n  return inspect(&p.left, bump(..)?)?\n')
    assert "'p.left' has a live read span or reference" in message, message

    source = source.replace("edit p:Pair", "edit p:word")
    message = refusal('  place cursor = p\n  return inspect(&p, bump(..)?)?\n')
    assert "'p' has a live read span or reference" in message, message


def package_calls(work):
    project = work/'packet'
    shutil.copytree(CORE/'tests/integration/packages/mixed',project)
    (project/'policy.vive').write_text("""frame module packet;
proc valid(input:bytes, val index:word, answer?:word) ok(input,index,answer) err(input,index) {
  let value:word;
  invoke packet.read(..) -> found, short;
found:
  return ok(answer = value != 0);
short:
  return ok(answer = 0);
}
""")
    # Forward by interface names across languages, independent of the reader's locals.
    (project/'reader.vive').write_text("""implements read in src offset decoded?
  bytes.read decoded src offset u32le ?
  return ok
end
""")
    for data, expected in [('01000000',1),('01',0)]:
        response = subprocess.check_output([CORE.parent/'vive','package','run',project,
                                            '--entry','packet.accept','--inputs','hex:'+data,'0',
                                            '--cache',work/'cache'])
        assert json.loads(response) == {'result':expected,'status':'ok'}


def embedded_markers(work):
    source = work / 'markers.vive'
    source.write_text("""// Expose the first real declaration after both kinds of slash note.
/*
import missing.vive
fn hidden
*/
proc value in val end:word result?:word ok = result err =
  surface\t{
    /* The next line belongs to this comment.
end
    */
    return
end
    ;
  } # done
end # next procedure

proc physical in val end:word result?:word ok = result err =
  surface\tframe {
    return ok(result =
end
    );
  }
end

fragment Complete()
  return ok(result = end);

proc generated in val end:word result?:word ok = result err =
  surface\tframe {
    /* These rows are hidden from import, family and header discovery.
import missing.vive
  expand Missing()
family Broken
fragment Bad
instantiate Nothing
codes Fake lookup missing
static for name in nowhere
fn broken
proc broken
signature bad
    */
    expand Complete()
  }
end

private fn adjust(edit x)
/* The closing row also contains a live update.
private fn adjust(garbage)
import missing.vive
  */ x +%= 3

proc inferred in val x:word value?:word ok = value err =
  set value x
  call adjust value -> good bad
good:
  return ok
bad:
  return err
end
""")
    for name in ('value', 'physical', 'generated'):
        run_cases(source, name, work, [(7, 7), (2**64 - 1, 2**64 - 1)])
    run_cases(source, 'inferred', work, [(4, 7), (2**64 - 1, 2)])


def generated_exchange(work):
    source = work / 'exchange.vive'
    source.write_text("""private record Group stamp:word derive forget
private proc mark in groups:buffer<Group> val x:word ok = err =
  surface frame {
    groups[0].stamp = x;
    return ok;
  }
end

fn stamped(x:word) -> result:word
  let groups:buffer<Group>
  buffer.init groups 1 ?
  on fail drop(groups)
  row = Group(0)
  buffer.put groups row ?
  invoke mark groups x ?
  result = groups[0].stamp
  drop groups
""")
    run_cases(source, 'stamped', work, [(7, 7), (2**64 - 1, 2**64 - 1)])


def main():
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        frame = work / SOURCE.name
        frame.write_text(SOURCE.read_text())
        caller = work / 'client.vive'
        caller.write_text('import frame_places.vive\n'
                          'proc client in val x:word out?:word ok = out err =\n'
                          '  call tagged x out ?\n  return ok\nend\n')
        run_cases(frame, 'rotate', work, [(1, 2), (1 << 63, 1)])
        run_cases(frame, 'swapped', work, [(3, 7), (25, 2**64 - 15)])
        check_framed(frame, 'swapped')
        run_cases(frame, 'rebound', work, [(0, 0), (3, 6)])
        check_framed(frame, 'rebound')
        run_cases(frame, 'staged', work, [(9, 12 << 8 | 9), (256, 11 << 8 | 12)])
        check_framed(frame, 'staged')
        run_cases(frame, 'tagged', work)
        run_cases(frame, 'observed', work, [(0, 0), (4, 6), (2**64 - 1, 2**64 - 1)])
        run_cases(caller, 'client', work)
        live = SOURCE.with_name('live_fields.vive')
        for name, cases in [
            ('measure', [(3, 16), (12, 12)]),
            ('scaled', [(0, 0), (3, 7)]),
            ('overwrite', [(0, 6), (7, 11)]),
            ('selected', [(0, 0), (1, 12)]),
            ('count_set', [(3, 0), (7, 2)]),
            ('positions', [(0, 141), (7, 841)]),
        ]:
            run_cases(live, name, work, cases)
            check_framed(live, name)
        edit_origins(work)
        forwarded_values(work)
        converted_calls(work)
        declared_properties(work)
        emitted_result(work)
        named_exits(work)
        qualified_inputs(work)
        typed_inputs(work)
        emitted_method(work)
        emitted_edit(work)
        shared_inputs(work)
        refusal_groups(work)
        returned_group_members(work)
        scoped_modes(work)
        input_defaults(work)
        named_families(work)
        imported_split(work)
        embedded_markers(work)
        generated_exchange(work)
        mixed_calls(work)
        selector_shadowing(work)
        packed_words(work)
        package_calls(work)
        # The second return argument still names the second place after a named first.
        frame.write_text(SOURCE.read_text().replace('low = x & 15, high = x >> 4', 'high = x & 15, x >> 4'))
        rejected = subprocess.run([BIN/'vive', 'check', frame], capture_output=True, text=True)
        assert rejected.returncode == 1 and "duplicate return destination 'high'" in rejected.stderr, rejected
        # Consuming an affine input on both paths invalidates a later release.
        frame.write_text(SOURCE.read_text().replace('ref.local(key, item);',
                                                     'drop(box);\n  ref.local(key, item);'))
        rejected = subprocess.run([BIN/'vive', 'check', frame], capture_output=True, text=True)
        assert rejected.returncode == 1 and 'box' in rejected.stderr, rejected
    print('Physical Surface procedures preserve split outputs, generic owner transfer and checked loans.')


if __name__ == '__main__':
    main()
