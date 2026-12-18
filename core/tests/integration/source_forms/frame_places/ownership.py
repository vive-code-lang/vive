"""Exercise caller loans, refusal outputs and ownership of returned group members."""
import json
import subprocess

from caller import BIN, check_framed, run, run_cases


def edit_origins(work):
    provider = work / 'counter.vive'
    provider.write_text('pub fn bump(edit cursor:word) -> next:word\n'
                        '  cursor = cursor +% 1\n'
                        '  return cursor\n'
                        'pub fn update(counts:mutbytes) -> status:word\n'
                        '  counts[0] = 1\n'
                        '  return 0\n')
    client = work / 'client.vive'
    source = 'import counter (bump, update)\npub fn entry(start:word) -> out:word\n'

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

    source = 'import counter (bump, update)\npub fn entry(counters:mutbytes) -> out:word\n'
    message = refusal('  return update(edit counters)\n')
    assert 'counts:mutbytes' in message and "Remove 'edit'" in message, message

    source = ('import counter (bump, update)\nrecord Pair left:word right:word\n'
              'fn inspect(src:ref<word>, ignored:word) -> out:word\n  ref.word(out, src)\n'
              'pub fn entry(edit p:Pair) -> out:word\n')
    client.write_text(source + '  return inspect(&p.left, bump(edit p.right))\n')
    subprocess.run([BIN/'vive', 'check', client], check=True, capture_output=True)
    message = refusal('  place cursor = p.left\n  return inspect(&p.left, bump(..))\n')
    assert "'p.left' has a live read span or reference" in message, message

    source = source.replace("edit p:Pair", "edit p:word")
    message = refusal('  place cursor = p\n  return inspect(&p, bump(..))\n')
    assert "'p' has a live read span or reference" in message, message


def forwarded_values(work):
    path = work / 'forward.vive'
    path.write_text("""places: word
record Item x:word derive copy forget
fn add_to(edit total, addend, extra)
  total = total +% addend +% extra
fn increment(val x) -> out => x +% 1
fn update(edit total, data:bytes) -> used
  total = total +% data.len
  return data.len
pub fn combined(val n) -> out
  total := 4
  field := Item(7)
  add_to(.., word(n), field.x)
  add_to(.., increment(n) +% 1, 0)
  let input:bytes
  bytes.window input "xy" 0 2 ?
  invoke update(.., input[1,1], size)?
  return total +% size
""")
    run_cases(path, combined=[(1, 17), (2**64 - 1, 13)])


def converted_calls(work):
    path = work / 'casts.vive'
    path.write_text("""places: word
fn emit<T>(take x:T, val n:word) -> y:T ! y
  y = move x
  guard n != 0
fn read(n) -> out
  x := u32(n)
  return word(emit(move x,n))
fn same(n) -> out ! out
  x := 9
  return emit(move x, n)
pub fn converted(val n) -> out
  if try invoke read(n,r)
    return r
  if try invoke same(n,s)
    return 17
  return s
""")
    run_cases(path, converted=[(0, 9), (2**32 - 1, 2**32 - 1), (2**32, 17)])


def refusal_groups(work):
    source = work / 'limits.vive'
    source.write_text("""places: word
places at:word
fn limits(n:word) -> count:word ! count:word at, tag code:u8
  if n == 0 fail 256 257 255 128
  return n
pub fn observe_limits(n:word):word
  if try invoke limits(..)
    return count
  return count + at + word(tag +% code)
""")
    run_cases(source, observe_limits=[(9, 9), (0, 640)])
    source.write_text(source.read_text().replace('! count:word', '! count:u8'))
    refused = subprocess.run([BIN/'vive', 'check', source], capture_output=True)
    assert refused.returncode and b"conflicting failure type for 'count'" in refused.stderr


def tuple_refusal(work):
    client = work / 'client.vive'
    client.write_text('''opaque record Receipt id:word
fn note(edit count:word, n:word):word
  count += 1
  return n *% 2
pub fn buy(n:word):word
  count := 10
  last:u8 := 7
  let current:Receipt
  on fail return word(last) +% count
  old age := Receipt(1), u8(n)
  drop old
  current last = match age
    0 => Receipt(2), 0
    _ => Receipt(3), u8(note(edit count,n))
  drop current
  return word(last) +% count

resource Claim id:word
fn pass<T>(take a:T):T => move a
fn pair<T>(take a b:T) -> left right:T
  return move a, pass(move b)
pub fn finish(n:word):word
  a := Claim(n)
  b := Claim(1)
  left right := pair(move a,move b)
  unpack left low
  unpack right high
  return low +% high
''')
    run_cases(client, buy=[(256, 17), (128, 18), (127, 265), (0, 10)], finish=[(8, 9)])
    check_framed(client, 'buy')


def returned_group_members(work):
    source = work / 'offers.vive'
    source.write_text("""signature Offer(take box:buffer<word>)
signature Pair(..left:Offer, ..right:Offer)
fn choose(..pair:Pair, n:word) -> pair.left.box ! pair.right.box
  if n == 0
    drop(pair.left.box)
    fail
  drop(pair.right.box)
pub fn pick(n:word) -> size:word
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
    run_cases(source, pick=[(1, 7), (0, 11)])
    source.write_text(source.read_text().replace('take box', 'edit box'))
    rejected = subprocess.run([BIN/'vive', 'check', source], capture_output=True)
    assert rejected.returncode and b"success result 'pair.left.box'" in rejected.stderr


def selector_shadowing(work):
    path = work / 'selector.vive'
    path.write_text("""record Cell item:word _frame2:word
places: word
fn inspect(edit cell:ref<Cell>, val code) -> result
  if code != 0
    let item:ref<word>
    ref.field item cell item
    ref.word result item
    return
  return 0
pub fn caller(val code) -> result
  packed := Cell(7, 99)
  view := &packed
  on fail
    drop packed
    fail
  value := inspect(edit view, code)
  drop packed
  return value
""")
    run_cases(path, caller=[(1, 7), (0, 0)])


if __name__ == '__main__':
    run(edit_origins, forwarded_values, converted_calls, refusal_groups, returned_group_members, tuple_refusal, selector_shadowing)
