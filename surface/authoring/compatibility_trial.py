"""Run unchanged callers on draft 522 (578b8cbd47) and a guarded candidate."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


# A sorting label has three digits. The old printer hard-wires gate 6.
# Adding the same default to the interface changes only the two tail calls.
ORIGINAL = '''pub fn dispatch(zone:word, lane:word=4):word => zone * 100 + lane * 10 + 6
pub record Label zone:word lane:word=4 derive copy forget
pub fn serial(tag:Label):word => tag.zone * 100 + tag.lane * 10 + 6
'''
EXTENDED = '''pub fn dispatch(zone:word, lane:word=4, gate:word=6):word => zone * 100 + lane * 10 + gate
pub record Label zone:word lane:word=4 gate:word=6 derive copy forget
pub fn serial(tag:Label):word => tag.zone * 100 + tag.lane * 10 + tag.gate
'''
ROUTING = '''import "depot.vive" (dispatch as route)
record Order zone lane:word derive copy forget
pub fn main(zone lane gate:word):word
  order := Order(zone, lane)
  a := route(.., 8)
  b := route(..order, 8)
  c := route(..order, lane: 8)
  d := route(..)
  e := route(zone, 4)
'''
PRINTING = '''import "depot.vive" (Label as Ticket, serial)
record Area zone:word derive copy forget
record Order zone lane:word derive copy forget
pub fn main(zone lane gate:word):word
  area := Area(zone)
  order := Order(zone, lane)
  a := serial(Ticket(..area, 8))
  b := serial(Ticket(..order, 8))
  c := serial(Ticket(..order, lane: 8))
  d := serial(Ticket(..area))
  e := serial(Ticket(zone, 4))
'''
PACK = '''  return (((a * 1000 + b) * 1000 + c) * 1000 + d) * 1000 + e
'''

# Each bit distinguishes a signed member, the preceding member, their
# difference, and the new member. Backend agreement alone is insufficient.
MEMBERS = '''fn allowed(n:i16):word => word(n in [{cells}])
pub fn main():word => allowed(-4) + 2 * allowed(15) + 4 * allowed(11) + 8 * allowed(19)
'''
CHANNELS = '''fn pixel(red {name} blue:word):word => red * 100 + view * 10 + blue
pub fn main():word => pixel(3, 7, 2)
'''
MODE = '''places: word
fn pixel(red, view blue:word):word => red * 100 + blue
pub fn main():word => pixel(3, 2)
'''

# On draft 522, changing only a discarded sample in an inactive arm can
# change both the wrapped successor of 255 and whether 256 is accepted.
SEQUENCE = '''fn advance<T:integer>(n:word) -> next:word prior:T
  value := T(n)
  return word(value +% 1), value
fn issue(n:word):word
  on fail return 999
  number _ := match n
    0 => 42, {peer}(0)
    _ => advance{pin}(n)
  return number
pub fn main():word => issue(0) * 1000000 + issue(255) * 1000 + issue(256)
'''


# A fresh singleton discard has no receiving type. In particular the
# first arm must not establish a destination that specializes the second.
SINGLE = '''fn rate<T:integer>(edit fee:word):T
  fee = T.bit_width
  return T(5)
pub fn main(k:word):word
  fee := 0
  _ := match k == 0
{arms}
  return fee
'''


# Both choices have local worker evidence even though their storage widens.
LOCAL = '''type Band = range<1,31,u8>
fn buy<T>(edit fee:word):T
  fail
fn bit(edit fee:word):bool
  fee += 7
  return true
fn digit(edit fee:word):word
  fee += 3
  return 2
bind buy<bool> bit
bind buy<word> digit
fn rate<T:integer>(edit fee:word, x:T):T
  fee += T.bit_width
  return x
pub fn main(k:word):word
  fee := 0
  r := Band(17)
  _ := match k < 3
{arms}
  return fee
'''


def cases(work):
    # A candidate can preserve the result (None), change the result
    # (an integer) or reject the source (required diagnostic fragments).
    # Five labels, in order: positional tail, tail with a supplied lane,
    # named override, omitted default, explicit lane. Locals are 2, 9, 7.
    for edition, depot, labels in [('original', ORIGINAL, 286_286_286_246_246),
                                   ('extended', EXTENDED, 248_298_286_246_246)]:
        (work / 'depot.vive').write_text(depot)
        for kind, client in [('call', ROUTING), ('constructor', PRINTING)]:
            yield f'{kind}:{edition}', client + PACK, ['2', '9', '7'], labels, None

    for source, expr, fee in [('input', 'rate(edit fee,r) else (if k == 1 then 17 else false)', 8),
                              ('predicate', 'buy(edit fee) else true', 7)]:
        arms = [f'    true => if k == 0 then {expr}', '    false => word(7)']
        for order, rows in [('first', arms), ('last', reversed(arms))]:
            yield f'local:{source}:{order}', LOCAL.format(arms='\n'.join(rows)), ['0'], fee, None

    # Neither the associated result nor the count takes its width from
    # the other match arm. The retained result observes the selected path.
    for kind, arg, value in [('associated', '0', 3), ('count', '1', 69), ('other', '2', 7)]:
        yield f'local:{kind}', '''type Count = word
interface Decode<Item>
  fn get(x:Self):Item
fn narrow(x:Count):u8 => u8(x)
impl Decode<u8> for Count
  get = narrow
fn pass<T:integer>(edit paid:word, v:T):T
  paid = T.bit_width
  return v
pub fn main(k:Count):word
  paid := 0
  _ kept := match k
    0 => Decode.get(k), 3
    1 => 1 <<% pass(edit paid, k), 5
    _ => u8(7), 7
  return kept +% paid
''', [arg], value, None

    for kind, expr, peer, expected, revised in [
            ('fixed', 'u8(1)', 'word', 8, None),
            ('default', '1', 'word', 64, None),
            ('narrow', '1', 'u8', 8, ('S_TYPE: Discarded result 1', 'Specify type arguments'))]:
        yield f'product:{kind}', f'''record Pair<A,B> left:A right:B derive copy forget
fn rate<T:integer>(edit paid:word):T
  paid += T.bit_width
  return T(5)
pub fn main(k:word):word
  paid := 0
  other := Pair({peer}(7),u8(7))
  _ := match k == 0
    true => Pair(rate(edit paid) +% {expr},1)
    false => other
  return paid
''', ['0'], expected, revised

    # A constructor evaluates its elements into their final slots.
    # A local scalar choice can finish before the product widens.
    shared = LOCAL.replace('pub fn main', '''record Cell<T> data:T derive copy forget
fn issue<T:integer>(edit fee:word):T
  fee = T.bit_width
  return T(5)
pub fn main''').replace('  _ := match', '  other := {peer}\n  _ := match')
    nested = 'if k == 1 then r else (if k == 0 then {}(edit fee) else true)'
    refused = ('S_TYPE: Discarded result 1', 'Specify type arguments')
    for ty, fee in [('u8', 8), ('word', 64)]:
        for kind, item, peer, charge, revised in [
                ('array', '[issue(edit fee),u8(1)]', f'[{ty}(7),{ty}(8)]', fee, refused if ty == 'word' else None),
                ('constrained', nested.format('issue'), f'{ty}(7)', fee, refused),
                ('local-bool', nested.format('buy'), f'{ty}(7)', 7, None)]:
            if kind != 'array':
                item, peer = f'Cell({item})', f'Cell({peer})'
            arms = f'    true => {item}\n    false => other'
            yield f'shared:{kind}:{ty}', shared.format(peer=peer, arms=arms), ['0'], charge, revised

        for kind, item, charge, revised in [
                ('literal', '.(rate(edit fee,1))', fee, refused if ty == 'u8' else None),
                ('nested', '.(.(issue(edit fee) +% 1))', fee, refused if ty == 'u8' else None),
                ('fixed', '.(rate(edit fee,u8(1)))', 8, None)]:
            arms = f'    true => {item}\n    false => other'
            yield f'conversion:{kind}:{ty}', shared.format(peer=f'{ty}(7)', arms=arms), ['0'], charge, revised

    arms = '    true => [issue(edit fee),-1]\n    false => other'
    signed = shared.replace('fee = T.bit_width', 'fee = T.bit_width +% T.is_signed')
    yield 'shared:signed', signed.format(peer='[i64(7),i64(8)]', arms=arms), ['0'], 65, None

    for kind, peer, fee, revised in [('parameter', 'p', 8, refused), ('integer', 'word(7)', 64, None),
                                     ('floating', 'f32(7)', 64, None)]:
        yield f'conversion:{kind}', f'''fn pass<T:integer>(edit fee:word, n:T):T
  fee += T.bit_width
  return n
fn bill<P:integer>(k:word, p:P):word
  fee := 0
  _ := match k == 0
    true => .(pass(edit fee,1))
    false => {peer}
  return fee
pub fn main(k:word):word => bill(k,u8(7))
''', ['0'], fee, revised

    for kind, peer, fee, revised in [('parameter', 'p', 64, None), ('integer', 'u8(7)', 64, None),
                                     ('single', 'f32(7)', 32, refused), ('double', 'f64(7)', 64, None)]:
        yield f'precision:{kind}', f'''fn price<F:float>(edit fee:word, n:F):F
  fee += F.bit_width
  return n
fn bill<P:integer>(k:word, p:P):word
  fee := 0
  _ := match k == 0
    true => .(price(edit fee,1.0) + 1.0)
    false => {peer}
  return fee
pub fn main(k:word):word => bill(k,u8(7))
''', ['0'], fee, revised

    array = 'if k == 0 then [rate(edit fee),u16(1)] else [u16(2),u16(3)]'
    bounded = '(if k == 0 then rate(edit fee) else true) ^ true'
    for kind, peer, expr, fee, revised in [
            ('narrow-array', '[u16(7),u16(8)]', array, 16, None),
            ('wide-array', '[word(7),word(8)]', array, 64, refused),
            ('fixed-array', '[word(7),word(8)]', array.replace('rate(', 'rate<u16>('), 16, None),
            ('bounded', 'word(7)', bounded, 64, None),
            ('bounded-narrow', 'u16(7)', bounded, 16, refused)]:
        yield f'conditional:{kind}', f'''fn rate<T:integer>(edit fee:word):T
  fee += T.bit_width
  return T(0)
pub fn main(k:word):word
  fee := 0
  other := {peer}
  _ := match k < 2
    false => other
    true => {expr}
  return fee
''', ['0'], fee, revised

    for kind, method, peer, fee, revised in [
            ('narrow', 'rate', 'u16(7)', 17, refused), ('wide', 'rate', 'word(7)', 65, refused),
            ('fixed', 'rate<u16>', 'word(7)', 17, None),
            ('child-narrow', 'row.rate', 'u16(7)', 19, refused),
            ('child-wide', 'row.rate', 'word(7)', 67, refused),
            ('child-fixed', 'row.rate<u16>', 'word(7)', 19, None)]:
        receiver = 'cover' if method.startswith('row.') else 'item'
        yield f'captured:{kind}', f'''record Row n:word derive copy forget
record Box row:Row derive copy forget
record Cover inner(row):Box derive copy forget
fn Row_rate<T:integer>(self:&Row,edit fee:word):T
  fee = T.bit_width +% self.n
  return T(0)
pub fn main(k:word):word
  fee := 0
  rows := [Row(1),Row(2)]
  covers := [Cover(Box(Row(3))),Cover(Box(Row(4)))]
  index := 0
  place item = rows[index]
  place cover = covers[index]
  index = 1
  _ := match k == 0
    true => {receiver}.{method}(edit fee)
    false => {peer}
  return fee
''', ['0'], fee, revised

    for kind, method, peer, fee, revised in [
            ('narrow', 'rate', 'u16(7)', 19, refused), ('wide', 'rate', 'word(7)', 67, refused),
            ('fixed', 'rate<u16>', 'word(7)', 19, None)]:
        yield f'opened:{kind}', f'''record Row n:word derive copy forget
variant Packet = Empty | Full row:Row derive copy forget
fn Row_rate<T:integer>(self:&Row,edit fee:word):T
  fee = T.bit_width +% self.n
  return T(0)
pub fn main(k:word):word
  fee := 0
  packet := Packet.Full(Row(3))
  with edit packet as Full(held)?
    _ := match k == 0
      true => packet.row.{method}(edit fee)
      false => {peer}
  return fee
''', ['0'], fee, revised

    for name, worker, peer, fee, revised in [
            ('same', 'rate', 'u8', 8, None), ('wide', 'rate', 'word', 64, refused),
            ('fixed', 'rate<u8>', 'word', 8, None)]:
        yield f'fragment:{name}', f'''record Twin<T> a:T b:T derive copy forget
fn rate<T:integer>(edit fee:word):T
  fee = T.bit_width
  return T(0)
fragment Pick(place k, place fee, place b, place other)
  _ := match k == 0
    true => Twin({worker}(edit fee), ..)
    false => other
pub fn main(k:word):word
  fee := 0
  seed := u8(1)
  b := word(7)
  other := Twin({peer}(2),{peer}(3))
  expand Pick(k,fee,seed,other)
  return fee
''', ['0'], fee, revised

    for name, seed, role, value in [
            ('loan', 'x := word(1)\n  seed := &x', 'place', 'seed'),
            ('length', 'seed:bytes := "AB"', 'syntax', 'seed.len'),
            ('bit', 'seed := u8(2)', 'syntax', 'seed.bits[0]'),
            ('window', 'seed:bytes := "AB"', 'syntax', 'seed.u16le[0,1][0]')]:
        yield f'product:{name}', f'''record Twin<T> a:T b:T derive copy forget
fn pass<T:integer>(edit fee:word,x:T):T
  fee = T.bit_width
  return x
fragment Pick(place k, place fee, {role} b, place other)
  _ := match k == 0
    true => .(pass(edit fee,1), ..)
    false => other
pub fn main(k:word):word
  fee := 0
  {seed}
  b := u8(7)
  other := Twin(word(2),word(3))
  expand Pick(k,fee,{value},other)
  return fee
''', ['0'], 64, None

    product = '.(1, ..)'
    local = 'if k == 0 then .(1, ..) else other'
    narrow, wide = 'Twin(u8(2),u8(3))', 'Twin(word(2),word(3))'
    for name, value, method, peer, fee, revised in [
            ('narrow', product, 'rate', narrow, 11, refused),
            ('wide', product, 'rate', wide, 67, refused),
            ('fixed', product, 'rate<u8>', wide, 11, None),
            ('local-narrow', local, 'rate', narrow, 11, None),
            ('local-wide', local, 'rate', wide, 67, None),
            ('relay', 'relay(..)', 'rate', 'word(7)', 67, refused),
            ('relay-fixed', 'relay(..)', 'rate<u8>', 'word(7)', 11, None)]:
        yield f'supplied:{name}', f'''record Row n:word derive copy forget
record Twin<T> a:T b:T derive copy forget
fn Row_rate<T:integer>(self:&Row,edit fee:word):T
  fee += T.bit_width +% self.n
  return T(0)
fn relay<T:integer>(b:T):T => b
fragment Pick(place k, syntax b, place other)
  _ := match k == 0
    true => {value}
    false => other
pub fn main(k:word):word
  fee := 0
  rows := [Row(3)]
  other := {peer}
  expand Pick(k,rows[0].{method}(edit fee),other)
  return fee
''', ['0'], fee, revised

    for name, operand in [('exposed', '..price'), ('stored', 'price.item.base')]:
        yield f'forwarded:{name}', f'''record Amount base:u8 derive copy forget
record Price item(base):Amount derive copy forget
fn charge<T:integer>(edit fee:word,base:T):T
  fee = T.bit_width
  return base
pub fn main(k:word):word
  fee := 0
  price := Price(Amount(u8(5)))
  _ := match k == 0
    false => word(7)
    true => charge(edit fee,{operand})
  return fee
''', ['0'], 8, None

    for kind, method, fee, revised in [('open', 'rate', 67, refused), ('fixed', 'rate<u16>', 19, None)]:
        yield f'delayed:{kind}', f'''record Row n:word derive copy forget
variant Packet = Empty | Full row:Row derive copy forget
fn Row_rate<T:integer>(self:&Row,edit fee:word):T
  fee = T.bit_width +% self.n
  return T(0)
pub fn main(k:word):word
  fee := 0
  packet := Packet.Full(Row(3))
  _ := match k == 0
    false => word(7)
    true =>
      with edit packet as Full(held)?
        yield packet.row.{method}(edit fee)
  return fee
''', ['0'], fee, revised

    # The old parser could select the exposed child from the binding,
    # but lost the very same path from the explicitly opened parent.
    yield 'opened:exposed', '''record Row n:word derive copy forget
record Inner row:Row derive copy forget
record Wrap box(row):Inner derive copy forget
variant Packet = Empty | Full payload:Wrap derive copy forget
fn Row_rate<T:integer>(self:&Row,edit fee:word):T
  fee = T.bit_width +% self.n
  return T(0)
pub fn main(k:word):word
  fee := 0
  packet := Packet.Full(Wrap(Inner(Row(3))))
  with edit packet as Full(held)?
    _ := match k == 0
      true => packet.payload.row.rate<u16>(edit fee)
      false => word(7)
  return fee
''', ['0'], ('S_NAME', 'unexpected qualified name', 'packet.payload.row.rate'), 19

    for kind, call in [('method', 'r.read(edit fee)'), ('function', 'Box_read(r,edit fee)')]:
        yield f'borrowed:{kind}', f'''record Box<T> item:T derive copy forget
fn Box_read<T:integer>(self:&Box<T>,edit fee:word):T
  fee = T.bit_width +% word(self.item)
  return self.item
fn bill(k:word, r:&Box<u8>):word
  fee := 0
  _ := match k == 0
    true => {call}
    false => word(7)
  return fee
pub fn main(k:word):word
  box := Box(u8(3))
  return bill(k,&box)
''', ['0'], 11, None

    for name, cells, mask in [('compact', '15 -4', 3), ('separated', '15, -4, 19', 11),
                              ('difference', '(15 -4), 19', 12)]:
        yield 'members:' + name, MEMBERS.format(cells=cells), [], mask, None
    yield 'members:mixed', MEMBERS.format(cells='15 -4, 19'), [], 12, (
        'S_SYNTAX', 'ambiguous set member', 'comma', 'parenthesize')

    yield 'view:quoted', CHANNELS.format(name='`view`'), [], 372, None
    yield 'view:mode', MODE, [], 302, None
    yield 'view:ambiguous', CHANNELS.format(name='view'), [], 372, (
        'S_SYNTAX', "ambiguous 'view' in input group", '`view`', 'comma')

    for peer, number in [('u8', 42_000_999), ('u16', 42_256_257)]:
        yield 'width:pinned:' + peer, SEQUENCE.format(peer=peer, pin=f'<{peer}>'), [], number, None
        yield 'width:discarded:' + peer, SEQUENCE.format(peer=peer, pin=''), [], number, (
            'S_TYPE: Discarded result 2', 'Specify type arguments')

    for width, fee in [('u8', 8), ('word', 64)]:
        call = '    true => rate(edit fee)'
        peer = f'    false => {width}(7)'
        for order, arms in [('first', [call, peer]), ('last', [peer, call])]:
            client = SINGLE.format(arms='\n'.join(arms))
            yield f'single:{order}:{width}', client, ['0'], fee, (
                'S_TYPE: Discarded result 1', 'Specify type arguments')
            pinned = client.replace('rate(edit fee)', 'rate<u8>(edit fee)')
            yield f'single:pinned:{order}:{width}', pinned, ['0'], 8, None
            typed = client.replace('_ := match', '_:word := match')
            yield f'single:typed:{order}:{width}', typed, ['0'], fee, 64
            yield f'single:typed-pinned:{order}:{width}', pinned.replace('_ :=', '_:word :='), ['0'], 8, None
            yield f'single:shared:{order}:{width}', client.replace('_ :=', '_ kept:word :='), ['0'], fee, None

            # The outer Band looks like evidence but cannot receive false.
            # The unresolved call cannot take its width from the other arm.
            nested = 'type Band = range<1,31,u8>\n' + client.replace('  fee :=', '  r := Band(17)\n  fee :=')
            nested = nested.replace('=> rate(edit fee)',
                                    '=> if k == 1 then r else (if k == 0 then rate(edit fee) else false)')
            yield f'single:nested:{order}:{width}', nested, ['0'], fee, (
                'S_TYPE: Discarded result 1', 'Specify type arguments')
            pinned = nested.replace('rate(edit fee)', 'rate<u8>(edit fee)')
            yield f'single:nested-pinned:{order}:{width}', pinned, ['0'], 8, None


def invoke(compiler, *args):
    try:
        run = subprocess.run([compiler, *args], capture_output=True, text=True, errors='replace', timeout=30)
    except OSError as exc:
        return dict(exit=None, error=exc.strerror)
    except subprocess.TimeoutExpired as exc:
        return dict(exit=None, error='timeout', stdout=(exc.stdout or b'').decode(errors='replace'),
                    stderr=(exc.stderr or b'').decode(errors='replace'))
    return dict(exit=run.returncode, stdout=run.stdout, stderr=run.stderr)


def observe(compiler, source, inputs, expected):
    # Admission precedes execution. An unexpectedly accepted program still
    # produces both observations, even when it should have been rejected.
    run = invoke(compiler, 'opt', 'probe', source, 'main', '--', *inputs)
    for key in ('stdout', 'stderr'):
        if key in run:
            run[key] = run[key].replace(str(source.parent), '.')
    if run.get('stdout', '').strip():
        try:
            data = json.loads(run['stdout'])
        except json.JSONDecodeError:
            pass  # Retain malformed output verbatim.
        else:
            if isinstance(data, dict):
                del run['stdout']
                for key in ('reference', 'native', 'match', 'firstMismatch', 'firstDifference'):
                    if key in data:
                        run[key] = data[key]
                if not {'reference', 'native', 'match'} <= data.keys():
                    run['unexpected_report'] = data
    if isinstance(expected, tuple):
        passed = (run['exit'] == 1 and 'stdout' in run and not run['stdout'].strip()
                  and all(part in run['stderr'] for part in expected))
        return dict(expected_diagnostic=expected, passed=passed, **run)
    want = dict(status='ok', result=expected)
    passed = (run['exit'] == 0 and run.get('match') is True
              and run.get('reference') == run.get('native') == want)
    return dict(expected=want, passed=passed, **run)


def trial(before, vive, work):
    versions = {name: invoke(exe, '--version') for name, exe in [('before', before), ('candidate', vive)]}
    passed = all(v['exit'] == 0 and v['stdout'].strip() for v in versions.values())
    results = {}
    source = work / 'caller.vive'
    for name, client, inputs, expected, candidate in cases(work):
        source.write_text(client)
        old = observe(before, source, inputs, expected)
        new = observe(vive, source, inputs, expected if candidate is None else candidate)
        results[name] = dict(inputs=inputs, before=old, candidate=new)
        passed = passed and old['passed'] and new['passed']
    return dict(versions=versions, results=results, passed=passed)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--before', required=True, help='installed draft 522 launcher')
    parser.add_argument('--vive', default='vive', help='candidate launcher')
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        report = trial(args.before, args.vive, Path(directory))
    print(json.dumps(report, indent=2))
    raise SystemExit(int(not report['passed']))
