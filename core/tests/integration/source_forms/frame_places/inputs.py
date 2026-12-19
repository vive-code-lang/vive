"""Check named groups, typed inputs and the checked source of each call."""
import json
import subprocess

from caller import BIN, check_framed, run, run_cases


def captured_debits(work):
    path = work / 'captured.vive'
    source = """frame Rate true:u8 unit:u16
frame Other true:u8 unit:u16
fn debit<T:integer,U:integer>(edit bill:word,n:T,scale:U,x:u8,y:u16)
  bill = word(n)*%1000 +% word(scale)*%100 +% word(x)*%10 +% word(y)
  if word(n) == word(scale) fail
fn raise(edit x:u8)
  x +%= 1
interface Ticket
  fn pay(self:&Self):word
record Fee amount:word derive copy forget
proc quote(edit price:word,%Rate)
  fee := Fee(7)
  sell := fn(val `true`:u8):word
    invoke raise(edit `true`)?
    using seller:Ticket := fn
      using buyer:Ticket := fn
        unit := u16(9)
        bills:word[1] := ..0
        if !try invoke debit(edit bills[0],%Rate,`true`,unit)
          return bills[0] +% 10000
        return bills[0] +% fee.amount
      return Ticket.pay(&buyer)
    return Ticket.pay(&seller)
  price = sell(u8(4))
pub fn purchase(seed:word):word
  `true` := u8(seed)
  unit := u16(1)
  price := 0
  invoke quote(price,`true`,unit)?
  return price
"""
    # The marker supplies the original pair. The individual places supply
    # the lexical parameter and local, even after two stored captures.
    path.write_text(source)
    run_cases(path, purchase=[(1, 11159), (3, 3166)])
    check_framed(path, 'purchase')
    path.write_text(source.replace('invoke debit(edit bills[0],', 'edit.call(debit,bills,0,'))
    run_cases(path, purchase=[(1, 11159), (3, 3166)])
    path.write_text(source.replace('%Rate,`true`,unit)', '%Rate,%Other)'))
    error = subprocess.run([BIN/'vive', 'check', path], capture_output=True)
    assert error.returncode == 1 and b"unbound frame '%Other'" in error.stderr, error.stderr
    assert b"(`true`, unit)" in error.stderr, error.stderr
    path.write_text(source.replace("invoke raise(edit `true`)?", "`true` := u8(6)"))
    error = subprocess.run([BIN/'vive', 'check', path], capture_output=True)
    assert error.returncode == 1 and b"duplicate local" in error.stderr, error.stderr


def captured_timing(work):
    path = work / 'timing.vive'
    path.write_text("""frame Fare rate:word fee:word
fn shift(edit value:word):word
  value +%= 100
  return 0
fn charge(first fee delta:word,edit current:word,unit:word,edit total:word)
  current +%= 1
  total +%= first +% fee +% delta +% current +% unit
  if first == 1 fail
interface Meter
  fn read(edit self:Self):word
proc stage(edit paid:word,%Fare) ok(paid, fee) err(paid, fee)
  using meter:Meter := fn
    src := 0
    saved := 7
    if try invoke charge(%Fare,shift(edit rate),%Fare,src => saved)
      return saved
    return saved +% 1000
  paid = Meter.read(edit meter)
pub fn ask(seed:word):word
  total := 0
  rate := seed
  fee := 2
  invoke stage(total,rate,fee)?
  return total
""")
    # The same frame supplies a value before shift and an edit after it.
    # Refusal leaves the staged destination unchanged.
    run_cases(path, ask=[(3, 111), (1, 1007)])
    check_framed(path, 'ask')

    # The outer rate parameter must stay live. Only the original Coin
    # moves into the till, where the first joined worker updates it.
    path.write_text("""frame Coin rate:word
proc buy(%Coin, due?:word) ok(=,due) err(=)
  rate +%= 10
  due = rate
fn extra(fee:word):word => fee
proc invoice(%Coin, bill?:word) ok(bill) err() !{spawn}
  reader := move fn(rate:word):word !{spawn}
    till := move fn():word !{spawn}
      invoke parallel buy(%Coin,due) | extra(2,tip)?
      return due +% tip
    return till()
  bill = reader(31)
pub fn charge(seed:word):word !{spawn}
  rate := seed
  invoke invoice(rate,bill)?
  return bill
""")
    run_cases(path, charge=[(3, 15)])
    check_framed(path, 'charge')


def named_exits(work):
    path = work / 'named.vive'
    path.write_text("""arithmetic wrapping
fn read(x:word, scale:word=2, bias:u8=1) -> value:word ! code:word
  if x == 0 fail 9
  return x * scale + word(bias)
pub fn named(seed:word) -> out:word
  scale := 3
  if !try invoke read(seed, value: first, code: reason)
    return reason
  invoke read(first, .., value: result, code: reason)?
  return result

pub fn status(x:word) -> value:word
  value = 7
  if try read(..)
    return value
  return value +% 1

fn charge(edit balance:word, fee:u8=7)
  balance += word(fee)
pub fn charged(fee:word):word
  balance := fee
  invoke charge(balance)?
  return balance

record Meter value:word derive copy forget
fn Meter_read(edit meter:Meter, n:word, step:word=2) -> value:word ! code:word
  meter.value += n
  if n == 0 fail 9
  return meter.value * step
pub fn measured(n:word) -> out:word
  meter := Meter(10)
  if !try invoke Meter_read(meter, n, value: first, code: reason)
    return reason
  if try invoke Meter_read(meter, .., step: 3, value: second)
    return first + second
  return code
""")
    run_cases(path, named=[(0, 9), (4, 19)], measured=[(0, 9), (4, 82)],
              status=[(0, 8), (4, 7)], charged=[(300, 307)])
    check_framed(path, 'charged')
    check_framed(path, 'status')
    check_framed(path, 'named')
    check_framed(path, 'measured')
    path.write_text(path.read_text().replace('meter.value += n', 'meter.value := n'))
    error = subprocess.run([BIN/'vive', 'check', path], capture_output=True)
    assert error.returncode == 1 and b'expected =, found :=' in error.stderr, error.stderr


def handler_defaults(work):
    path = work / 'charges.vive'
    path.write_text("""fn credit(edit item:word, edit total:word, fee:u8=9)
  total +%= word(fee)
fn charge(edit left right:mutslice<word>, edit total:word, fee:word=7, offset:i16=-3)
  total +%= fee +% offset.bits
pub fn go(seed:word):word
  let rows:buffer<word>
  buffer.init rows 1 ?
  using rows
  item := 1
  buffer.put rows item ?
  total := seed
  fee := 90
  offset := i16(30)
  edit.call(credit, rows, 0, ..) ?
  split.call(charge, rows, 1, ..) ?
  ranges.call(charge, rows, 0, 1, 1, 1, .., fee, offset) ?
  return total
""")
    run_cases(path, go=[(0, 133), (13, 146)])
    check_framed(path, 'go')


def qualified_inputs(work):
    path = work / 'groups.vive'
    source = """arithmetic wrapping
signature Point(x view:word)
fn score(..left:Point, ..right:Point) -> total:word ! code:word
  if left.x == 0 fail 9
  return 1000 * left.x + 100 * left.view + 10 * right.x + right.view
fn adjusted(..left:Point, ..right:Point):word
  if left.x == 2 return score(..left, ..right, right.x: 7)
  return score(.., right.x: 3)
fn handled(..a:Point, ..b:Point):word
  if try invoke score(..a ..b right.x: 7 total: n code: why)
    return n
  return why
pub fn routed(seed:word):word => handled(seed, 2, 3, 4)
pub fn labels(seed:word) -> out:word
  if !try invoke score(seed, left.view: 2, right.x: 3, right.view: 4, total: n, code: reason)
    return reason
  return n + adjusted(left.x: seed left.view: 2 right.x: 9 right.view: 4)
"""
    path.write_text(source)
    run_cases(path, labels=[(0, 9), (1, 2468), (2, 4508)], routed=[(0, 9), (1, 1274), (2, 2274)])
    check_framed(path, 'labels')
    check_framed(path, 'routed')
    for text, diagnostic in [
        (source.replace('adjusted(left.x:', 'adjusted(x:'), b"missing required input 'left.x'"),
        (source.replace('score(seed, left.view:', 'score(.., left.view:'), b"no visible place 'left.x'"),
    ]:
        path.write_text(text)
        rejected = subprocess.run([BIN/'vive', 'check', path], capture_output=True)
        assert rejected.returncode == 1 and diagnostic in rejected.stderr, rejected.stderr


def projected_inputs(work):
    path = work / "projected.vive"
    path.write_text("""record Price base:word derive copy forget
record Order price:Price derive copy forget
signature Cost(edit base:word, fee:word=7)
fn charge(..price:Cost) -> total:word ! code:word
  price.base +%= price.fee
  if price.base == 7 fail 77
  return price.base
fn see(base:&word) -> n:word
  ref.word n base
pub fn invoice(seed:word):word
  order := Order(Price(seed))
  if try invoke charge(..order, total: bill, code: why)
    invoke see(..order.price, n)?
    return bill +% n
  return why +% order.price.base
record Bid price else:word derive copy forget
signature Offer bid:Bid
signature Lot(..offer:Offer)
fn grouped(..lot:Lot):word = core(result)
  locals lot:word
  set lot lot.offer.bid.price
  read.place result lot.offer.bid.else
  sub result lot result
  return ok
end
pub fn discount(seed:word):word => grouped(Bid(seed,3))
record Listing bid:Bid derive copy forget
fn quote(..stock:Offer, edit other:Listing):word = core(result)
  locals stock:Listing
  dup stock other
  set other.bid.price 1
  read.place result stock bid price
  return ok
end
pub fn quoted(x:word):word
  other := Listing(Bid(x,0))
  return quote(Bid(11,0),edit other)
record Bin items:array<word,2> derive copy forget
signature Inventory edit bin:Bin
fn restock(edit value:word)
  value +%= 1
fn top_up(..stock:Inventory, index:word) = core
  edit.call restock stock.bin.items index ?
  return ok
end
pub fn inventory(index:word):word
  bin := Bin([5 6])
  top_up(edit bin,index)
  return bin.items[index]
fn count(x:word, y:u8) -> value:word => x +% word(y)
record AddOn fee:u8 derive copy forget
fn bump(edit value:word):word
  value +%= 1
  return 1
proc collect(base:word, tick:word) ok(=) err(=)
  base +%= tick
  if base == 2 fail
record Entry repr C bits:word derive copy forget
pub fn encoded(seed:word):word
  rows:Entry[2] := [Entry(seed),Entry(9)]
  steps:u32[1] := .(2)
  if !try invoke collect(rows[..1][seed & 1].bits,steps[0].bits)
    return 1000 +% rows[0].bits
  return rows[0].bits
pub fn adjusted(seed:word):word
  price := Price(seed)
  addon := AddOn(7)
  place base = price.base
  place y = addon.fee
  bill := fn():word
    invoke count(price.base,y,due)?
    return due
  if !try invoke collect(..,bump(edit base))
    return bill() +% 1000
  return bill()
record Purse items:buffer<word>
fn tally(view base:&word, view items:buffer<word>, tick:word):word
  return base +% items[0] +% tick
fn read_base(view base:&word,tick:word):word => base +% tick
pub fn receipt(seed:word):word
  slots:word[2] := ..0
  slots[1] = seed
  place base = slots[1]
  let cash:buffer<word>
  buffer.repeat(cash,1,7)?
  using purse := Purse(move cash)
  place items = purse.items
  invoke tally(..,bump(edit base),total)?
  return total +% read_base(..,bump(edit base))
fn consume(take a b:buffer<word>, x:word) -> total:word
  total = a.len +% b.len +% x
  drop(a,b)
pub fn initialize(seed:word):word
  invoke count(..3, n)?
  on fail return 99
  invoke consume(..0, seed + 1, total)?
  return n +% total
""")
    run_cases(path, invoice=[(0, 84), (6, 26)], discount=[(9, 6)], quoted=[(19, 19)],
              inventory=[(0, 6), (1, 7), (2, None)], initialize=[(2, 9), (2**64 - 1, 99)],
              adjusted=[(0, 1009), (3, 12)], receipt=[(3, 16)],
              encoded=[(0, 1002), (1, None), (2, 4)])
    check_framed(path, "encoded")
    check_framed(path, "receipt")
    check_framed(path, "adjusted")
    check_framed(path, "discount")
    check_framed(path, "quoted")
    check_framed(path, "inventory")
    check_framed(path, "invoice")
    check_framed(path, "initialize")


def typed_inputs(work):
    path = work / 'literals.vive'
    source = """type Tag = u8
domain Rank = 0..=7
fn decode(x:word, tag:Tag, rank:Rank, unit:f32, ready:bool) -> value:word
  guard x != 0, ready, unit.bits == 0x40200000
  return x +% word(tag) +% word(rank)
pub fn literal(seed:word) -> out:word
  if try invoke decode(seed, 0xff, 0b11, 2.5, true, result)
    return result
  return 9
"""
    path.write_text(source)
    run_cases(path, literal=[(0, 9), (4, 262)])
    check_framed(path, 'literal')
    for valid, invalid, reason in [('0xff', '256', b'outside u8'), ('0b11', '0b1000', b'outside range')]:
        path.write_text(source.replace(valid, invalid))
        rejected = subprocess.run([BIN/'vive', 'check', path], capture_output=True)
        assert rejected.returncode == 1 and reason in rejected.stderr, rejected.stderr


def shared_inputs(work):
    path = work / 'shared.vive'
    source = """signature edit: item:word
fn add(view item, view:word) -> total:word
  return item +% view
pub fn shared(seed:word) -> result:word => add(seed, 2)
fn increment(edit n:word):word
  n +%= 1
  return n
type Bias = word
proc bump(n scale:word, edit bias:Bias, view step:word) ok(=) err(=)
  n +%= scale *% step +% bias
  if step == 1 fail
pub fn bumps(seed:word):word !{spawn}
  n := seed
  if !try invoke bump(n, 0x2, 0b10, increment(edit n)) return n
  m := seed
  invoke parallel bump(n, 2, 1, ..2) | bump(m, 3, 0x0_0, seed +% 4)?
  return n +% m
"""
    path.write_text(source)
    run_cases(path, shared=[(41, 43)], bumps=[(0, 5), (4, 50)])
    check_framed(path, 'shared')
    check_framed(path, 'bumps')
    path.write_text(source.replace('return item +% view', 'item +%= view\n  return item'))
    rejected = subprocess.run([BIN/'vive', 'check', path], capture_output=True)
    assert rejected.returncode == 1 and b'read-only' in rejected.stderr, rejected.stderr


def generated_cut(work):
    path = work / 'counter.vive'
    source = """pub family Build name
  pub frame {name} n:word x:word
    expose n x
    state idle n
instantiate Build Counter
proc pick(a b c:word, result?:word) -> result
  return a
proc choose(%Counter, out?:word) ok(=,out) err(=)
  x = 3
  y := 8
  invoke pick(%Counter, y, out)?
pub fn selected(n:word):word
  a := n
  b := n
  invoke choose(a, b, out)?
  return out
pub fn raw(n:word):word = core(result)
  locals x:word y:word
  set x 3
  set y 8
  call pick %Counter y result ?
  return ok
end
"""

    def uses(text, value):
        path.write_text(text)
        run_cases(path, selected=[(42, value)], raw=[(42, value)])
        report = subprocess.check_output([BIN/'surfaceCompiler', 'api', path])
        return json.loads(report)['frames']['Counter']

    # Both positions start at n. Assigning x inside choose keeps the named values
    # fixed when the family changes the order of its fields.
    before = uses(source, 42)
    other = uses(source.replace('state idle n', 'state idle x'), 42)
    after = uses(source.replace('n:word x:word', 'x:word n:word'), 3)
    moved = uses(source.replace('%Counter, y', 'y, %Counter').replace('%Counter y', 'y %Counter'), 8)
    assert before['states']['idle'] == [0] and other['states']['idle'] == [1]
    assert before['exposed']['n'] == 0 and after['exposed']['n'] == 1
    assert moved == before


def supplied_group(work):
    path = work / 'pair.vive'
    source = """frame Pair n:word x:word
fn pick(extra a b:word):word => a
pub fragment Select(place extra, syntax members, place result)
  invoke pick(extra, members, result)?
proc choose(%Pair, out?:word) ok(=,out) err(=)
  x = 3
  y := 8
  expand Select(y, %Pair, out)
pub fn selected(n:word):word
  a := n
  b := n
  invoke choose(a, b, out)?
  return out
pub family Make name members
  proc via(%{members}, out?:word) ok(=,out) err(=)
    x = 3
    y := 8
    invoke pick(y, %{members}, out)?
  pub fn {name}(n:word):word
    a := n
    b := n
    invoke via(a, b, out)?
    return out
instantiate Make bound Pair
"""
    for slots, value in (('n:word x:word', 42), ('x:word n:word', 3)):
        path.write_text(source.replace('n:word x:word', slots))
        run_cases(path, selected=[(42, value)], bound=[(42, value)])
        report = subprocess.check_output([BIN/'surfaceCompiler', 'api', path])
        assert b'Pair' not in report


def opaque_cut(work):
    path = work / 'wallet.vive'
    meter = 'pub record Meter value:word derive copy forget\n'
    (work / 'maker.vive').write_text(meter)
    source = """pub opaque record Wallet balance:Meter derive copy forget
pub family Build name T
  frame {name} left:T right:Meter
instantiate Build Pair Meter
fn first(a b:Meter):word => a.value
family Price name
  proc select_pair(%Pair, out?:word) ok(=,out) err(=)
    right = Meter(3)
    invoke first(%Pair, out)?
  fn {name}(box:&Wallet):word
    a := Meter(42)
    b := Meter(42)
    invoke select_pair(a, b, out)?
    return out +% box.balance.value
instantiate Price quote
pub fn read(seed:word):word
  box := Wallet(Meter(seed))
  return quote(&box)
"""
    private = 'family Mint name\n  record {name} value:word derive copy forget\ninstantiate Mint Meter\n'
    for declaration in (meter, 'pub import maker (Meter)\n', private):
        for order, result in ((('left', 'right'), 47), (('right', 'left'), 8)):
            fields = {'left': 'left:T', 'right': 'right:Meter'}
            slots = ' '.join(fields[n] for n in order)
            path.write_text(declaration + source.replace('left:T right:Meter', slots))
            run_cases(path, read=[(5, result)])
            report = subprocess.check_output([BIN/'surfaceCompiler', 'api', path])
            assert b'balance' not in report and b'Pair' not in report
            if declaration == private:
                assert b'Meter' not in report
            else:
                assert 'Meter' in [r['name'] for r in json.loads(report)['nominals']]


def grouped_cut(work):
    path = work / 'cut.vive'
    source = """frame State data:word held:word
  expose data
proc adjust(%State)
  data +%= held
proc via(%State)
  place current = data
  invoke adjust(..)?
  current +%= 1
proc assign(delta:word, %State) ok(delta, %State) err(delta, %State)
  data = delta
fragment Fill(place delta, syntax members)
  invoke assign(.., members)?
proc fill_state(%State, view seed:word)
  delta := 7
  expand Fill(seed, %State)
pub fn filled(seed:word):word
  held := 1
  data := 11
  invoke fill_state(data, held, seed)?
  return data
pub fn placed(seed:word):word
  held := seed
  data := 11
  invoke via(data, held)?
  return data
proc one(item:word, delta:word, %State)
  held +%= item
  data +%= delta
proc two(a b:mutslice<word>, delta:word, %State)
  held +%= 1
  data +%= delta
  if delta == 7 fail
fragment Pair(place rows, place delta, syntax state)
  split.call(two, rows, 1, .., state) ?
proc pair_state(%State, view seed:word)
  let rows:buffer<word>
  buffer.init rows 1 ?
  using rows
  x := 13
  buffer.put rows x ?
  delta := seed +% 7
  edit.call(one, rows, 0, seed, ..) ?
  expand Pair(rows, seed, %State)
  if try ranges.call(two, rows, 0, 1, 1, 1, ..)
    held +%= 42
pub fn handlers(seed:word):word
  data := 10
  held := 1
  invoke pair_state(data, held, seed)?
  return data +% held
proc echo<T>(item:T, %State, answer?:T) ok(item,%State,answer) err(=)
  data +%= 1
  answer = item
proc advance<T>(item:T, view bias:word, %State, val step:word)
  step +%= 1
  data +%= bias +% step
proc combine<T,I:integer>(item:T, view base:I, %State, val fee:I, total?:I) ok(item,base,%State,fee,total) err(=)
  total = base +% fee
proc infer_state(%State, view seed:word, result?:word) ok(=,result) err(=)
  input := seed
  invoke echo(input, .., answer: echoed)?
  let rows:buffer<u8>
  buffer.init rows 1 ?
  using rows
  x := u8(13)
  buffer.put rows x ?
  edit.call(echo, rows, 0, .., byte) ?
  step := u8(255)
  invoke advance(input, .., bias: byte)?
  edit.call(advance, rows, 0, byte, ..) ?
  wide := u16(1)
  invoke combine(input, step, %State, wide, first)?
  edit.call(combine, rows, 0, wide, %State, step, second) ?
  edit.call(combine<u8>, rows, 0, wide, %State, 255, third) ?
  guard first == 256, second == 256, third == 256
  result = echoed +% word(byte) +% data +% word(step)
pub fn inferred(seed:word):word
  data := 11
  held := 7
  invoke infer_state(data, held, seed, result)?
  return result
frame Counter rounds:u8
proc score(%State, view xs:view<word>, edit sum:word, %Counter, view bias:word, answer?:word) ok(%State,xs,sum,%Counter,bias,answer) err(=)
  rounds +%= 1
  sum +%= bias
  answer = xs[0] +% sum
fn head(xs:view<word>):word => xs[0]
proc select_state(%State, %Counter, view seed:word, result?:word) ok(=,result) err(=) !{spawn}
  values:word[2] := [seed,7]
  total := 0
  invoke score(%State, values[..1], edit total, %Counter, seed +% 1, first)?
  invoke parallel score(%State, values[..1], edit total, %Counter, first +% 1, second) | head(values[1..2], third)?
  result = second +% third +% word(rounds)
pub fn selected(seed:word):word !{spawn}
  data := 0
  held := 7
  rounds := u8(255)
  invoke select_state(data, held, rounds, seed, result)?
  return result
frame OctetRate low:u8
frame Receipt wide:u16
  state Due
fn levy<T:integer,U:integer>(amount:T, edit cash:U) -> rebate:T
  cash +%= 1
  return amount +% 1
proc charge(edit cash:u16[1], %OctetRate, %Receipt.Due, result?:word) ok(cash,%OctetRate,%Receipt,result) err(=)
  high := u16(255)
  invoke levy(%OctetRate, edit cash[0], small)?
  invoke levy(high, edit cash[0], %Receipt)?
  result = word(small) +% word(wide)
pub fn rates(seed:word):word
  low := u8(255)
  let wide:u16
  cash:u16[1] := ..0
  cash[0] = u16(seed)
  invoke charge(edit cash, low, wide, result)?
  return word(cash[0]) +% result
frame Counts true:u8 false:u8
  state First true
fn tick<T:integer,U:integer>(edit cursor:U, count:T) -> next:T
  cursor +%= 1
  return count +% 1
proc count_next(%Counts.First) ok(%Counts) err(=)
  rows:u16[1] := ..0
  invoke tick(edit rows[0], %Counts)?
pub fn counted(seed:word):word
  `true` := u8(seed)
  let `false`:u8
  invoke count_next(`true`, `false`)?
  return word(`false`)
"""
    path.write_text(source)
    run_cases(path, placed=[(13, 25)], filled=[(13, 13)], handlers=[(0, 33), (13, 114)],
              inferred=[(17, 836)], selected=[(0, 11), (4, 27)], rates=[(254, 512), (65535, 257)],
              counted=[(23, 24), (255, 0)])
    for name in ('placed', 'filled', 'handlers', 'inferred', 'selected', 'rates', 'count_next', 'counted'):
        check_framed(path, name)
    for unbound in ('%Counts', '..'):
        path.write_text(source.replace('count_next(`true`, `false`)', f'count_next({unbound})'))
        rejected = subprocess.run([BIN / 'vive', 'check', path], capture_output=True)
        assert rejected.returncode == 1 and b'%Counts' in rejected.stderr, rejected.stderr
        assert b'`true`, `false`' in rejected.stderr, rejected.stderr
    for args in ('..', '.., %State'):
        unpassed = source.replace(', syntax members', '').replace('Fill(seed, %State)', 'Fill(seed)')
        path.write_text(unpassed.replace('.., members', args))
        rejected = subprocess.run([BIN/'vive', 'check', path], capture_output=True)
        assert rejected.returncode == 1 and b'%State' in rejected.stderr, rejected.stderr
    for call in ('invoke adjust()?', 'adjust()'):
        path.write_text(source.replace('invoke adjust(..)?', call))
        rejected = subprocess.run([BIN / 'vive', 'check', path], capture_output=True)
        assert rejected.returncode == 1 and b"'adjust' expects 2 arguments" in rejected.stderr, rejected.stderr


def grouped_destination(work):
    path = work / 'sum.vive'
    source = """frame Parts lhs:u8 rhs:u8
frame Pair rhs:u8 total:u16
  state Ready rhs
proc push(edit value:u8,view lhs:u8,%Pair.Ready) ok(value,lhs,%Pair) err(value,lhs,%Pair.Ready)
  value = rhs
  guard lhs != 0
  total = u16(lhs) +% u16(rhs)
frame Count units:u8
frame Receipt rate:u8 charge:u16
  state Due rate
proc deliver(%Count, %Receipt.Due) ok(%Count,%Receipt) err(=)
  rows:u8[1] := ..0
  invoke push(edit rows[0], %Count, %Receipt)?
pub fn delivered(seed:word):word
  units := u8(seed)
  rate:u8 := 7
  let charge:u16
  invoke deliver(units, rate, charge)?
  return word(charge)
fragment Push(place dest, syntax pair, syntax result)
  edit.call(push, dest, 0, pair, result)?
proc sum_parts(%Parts, answer?:word) ok(=,answer) err(=)
  rows:u8[1] := ..0
  expand Push(rows, %Parts, amount)
  answer = word(amount) +% word(rows[0])
pub fn sum(seed:word):word
  lhs := u8(seed)
  rhs:u8 := 7
  invoke sum_parts(lhs, rhs, answer)?
  return answer
pub fn selected(seed:word):word
  x := u8(seed)
  rhs:u8 := 7
  rows:u8[1] := ..0
  on fail return word(rows[0]) +% 100
  invoke push(edit rows[0], x +% 1, rhs, amount)?
  return word(amount) +% word(rows[0])
"""
    path.write_text(source)
    run_cases(path, sum=[(42, 56), (255, 269), (256, None)], selected=[(42, 57), (255, 107), (256, None)])
    run_cases(path, delivered=[(42, 49), (0, None)])
    check_framed(path, 'delivered')
    check_framed(path, 'selected')
    check_framed(path, 'sum')
    path.write_text(source.replace('edit.call(push, dest, 0, pair, result)?',
                                   'invoke push(edit dest[0], pair, result)?'))
    run_cases(path, sum=[(42, 56), (0, None)])
    check_framed(path, 'sum')
    path.write_text(source.replace('expand Push(rows, %Parts, amount)', 'edit.call(push, rows, 0, 2, rhs, amount)?'))
    run_cases(path, sum=[(42, 16)])
    check_framed(path, 'sum')
    path.write_text(source.replace('pair, result)?', 'pair, amount)?'))
    error = subprocess.run([BIN/'vive', 'check', path], capture_output=True)
    assert error.returncode == 1 and b"list 'amount' after local" in error.stderr, error.stderr

    path.write_text("""import std.channel
frame G x:word y:word
  expose x y
proc mark(@tx, edit row:word, %G, out?:word) ok(=,out) err(=)
  row = x
  out = y
pub proc main(@tx,@rx,%G, answer?:word) ok(=,answer) err(=)
  rows:word[1] := ..0
  edit.call(mark, rows, 0, x, y, out)?
  answer = out +% rows[0]
""")
    check_framed(path, 'main')


def repeated_outputs(work):
    path = work / 'repeated.vive'
    path.write_text("""fn next(edit cursor:word) -> part:word ! part
  if cursor == 0 fail 7
  part = cursor
  cursor -%= 1
pub fn total(val n:word):word
  sum := 0
  while try invoke next(n, part)
    sum +%= part
  return sum +% part
pub fn attempts(val n:word):word
  count := 0
  repeat
    count +%= 1
  until !try invoke next(n, part)
  return count +% part
""")
    run_cases(path, total=[(0, 7), (3, 13)], attempts=[(0, 8), (3, 11)])
    for name in ('total', 'attempts'):
        check_framed(path, name)


def worker_cut(work):
    path = work / 'worker.vive'
    source = """fn idle()
  return
fn check(n:word)
  guard n > 3
pub fn run(n:word):word !{spawn}
  invoke parallel check(..) | idle() else refused
  return n
  refused:
  return 0
"""
    path.write_text(source)
    run_cases(path, run=[(6, 6), (2, 0)])
    check_framed(path, 'run')
    path.write_text(source.replace('check(..)', 'check()'))
    rejected = subprocess.run([BIN / 'vive', 'check', path], capture_output=True)
    assert rejected.returncode == 1 and b"'check' expects 1" in rejected.stderr, rejected.stderr


def scoped_modes(work):
    source = work / 'modes.vive'
    source.write_text("""fn pair(n:word) -> first second:word => n,n
fn advance(edit dst:word, by:word)
  dst +%= by
pub fn sum(n:word):word
  total := 3
  if n != 0
    invoke pair(n, edit, right)?
    guard edit == right
  advance dst:edit total by:n
  return total
fn combine(take item:word, n:word):word => item +% n
pub fn shadowed(edit:word):word
  move := 1
  advance(edit move, edit)
  advance edit move edit
  return combine(move move, edit)
""")
    run_cases(source, sum=[(0, 3), (4, 7)], shadowed=[(7, 22)])
    check_framed(source, 'sum')
    check_framed(source, 'shadowed')


def boolean_names(work):
    path = work / 'names.vive'
    source = """fn marked(`true`:word, on:bool):word
  if on return `true`
  return 4
pub fn choices(`true`:word):word
  `false` := marked(true: `true`, on: true)
  invoke marked(`false`, false, tail)?
  `false` +%= tail
  return `false`
"""
    path.write_text(source)
    run_cases(path, choices=[(0, 4), (9, 13)])
    for role in ('true', 'false'):
        path.write_text(source.replace(f'`{role}`', role, 1))
        error = subprocess.run([BIN/'vive', 'check', path], capture_output=True)
        assert error.returncode == 1 and b'Boolean literal' in error.stderr, error.stderr


def grouped_roles(work):
    path = work / 'bits.vive'
    source = """frame Bits true:word false:word
  state Input true
proc mark(%Bits.Input, `else`:word) ok(%Bits, `else`) err(=)
  add := fn(delta:word):word => `true` +% delta
  `false` = add(`else`)
proc save(edit dst:word,%Bits.Input, view `else`:word) ok(=) err(=)
  dst = `else`
proc pass(%Bits.Input, view `else`:word) ok(%Bits,`else`) err(=)
  rows:word[1] := ..0
  edit.call(save, rows, 0, ..)?
  invoke mark(%Bits,rows[0])?
pub fn bits(seed:word):word
  invoke pass(seed,out,7)?
  return out
pub fn raw(`true`:word):word = core(result)
  locals false:word
  call mark %Bits 7 ?
  set result false
  return ok
end
"""
    path.write_text(source)
    run_cases(path, bits=[(42, 49)], raw=[(0, 7)])
    check_framed(path, 'bits')
    low = work / 'export.vive'
    subprocess.run([BIN/'surfaceCompiler', 'emit-core-export', path, '--entry', 'bits', '-o', low], check=True)
    run_cases(low, bits=[(2**64 - 1, 6)])
    path.write_text(source.replace('`else`', '`true`'))
    error = subprocess.run([BIN/'vive', 'check', path], capture_output=True)
    assert error.returncode == 1 and b'duplicate argument name' in error.stderr, error.stderr

    source = """frame Bias else:word
proc add(edit cell:word, %Bias)
  cell +%= `else`
pub fn shifted(`else`:word):word
  cells:word[1] := ..0
  invoke add(edit cells[0], `else`)?
  invoke add(edit cells[0], `else`)?
  return cells[0]
proc forward_bias(%Bias, out?:word) ok(=,out) err(=)
  value := 0
  invoke add(value, %Bias)?
  cells:word[1] := ..0
  forward := fn()
    edit.call(add,cells,0,%Bias)?
  forward()
  out = value +% cells[0]
pub fn captured(seed:word):word
  invoke forward_bias(seed, out)?
  return out
"""
    path.write_text(source)
    run_cases(path, shifted=[(42, 84)], captured=[(42, 84)])
    check_framed(path, 'shifted')
    check_framed(path, 'captured')
    for peer in ('%Bias', '`else`'):
        path.write_text(source.replace('edit.call(add,cells,0,%Bias)', f'invoke add(edit cells[0], {peer})'))
        run_cases(path, captured=[(42, 84)])
        check_framed(path, 'captured')


if __name__ == '__main__':
    run(captured_debits, captured_timing, named_exits, handler_defaults, qualified_inputs, projected_inputs, typed_inputs, shared_inputs, generated_cut, supplied_group, opaque_cut, grouped_cut, grouped_destination, repeated_outputs, worker_cut, scoped_modes, grouped_roles, boolean_names)
