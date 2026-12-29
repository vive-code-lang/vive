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


def resident_frame_authority(work):
    vendor = work / 'vendor.vive'
    client = work / 'client.vive'
    declarations = """pub frame Lease xs:mutslice<word>
pub proc mark(%Lease,edit paid:word)
  paid = 42
pub frame Cell item:word
pub proc charge(%Cell, edit paid:word)
  paid = item +% 1
pub proc settle(left:mutslice<word>, %Lease, edit paid:word)
  paid = left[0] +% xs[0]
"""
    # Only the second resident of settle requires a frame identity.
    calls = {
        'window': 'invoke mark(data[..],edit cash)?',
        'element': 'edit.call(charge, data, 0, cash)?',
        'halves': 'split.call(settle, data, 1, cash)?',
        'ranges': 'ranges.call(settle, data, 0, 1, 1, 2, cash)?',
    }
    entries = {}
    for name, call in calls.items():
        entries[name] = f"""pub fn {name}(seed:word):word
  let data:buffer<word>
  buffer.init data 2 ?
  using data
  first := seed
  second := 7
  buffer.put data first ?
  buffer.put data second ?
  cash := 0
  {call}
  return cash
"""
    # The defining module may supply ordinary storage for its own frames.
    vendor.write_text(declarations + ''.join(entries.values()))
    run_cases(vendor, window=[(5, 42)], element=[(5, 6)], halves=[(5, 12)], ranges=[(5, 12)])

    vendor.write_text(declarations)
    for name, entry in entries.items():
        client.write_text('import vendor (mark, charge, settle)\n' + entry)
        refused = subprocess.run([BIN/'vive', 'check', client], capture_output=True)
        assert refused.returncode == 1 and b'frame mismatch' in refused.stderr, (calls[name], refused)

    # Forwarding the genuine child must work without ownership of Lease.
    relay = """import vendor (Lease, mark)
pub proc relay(%Lease, edit paid:word)
  invoke mark(%Lease, edit paid)?
"""
    client.write_text(relay)
    subprocess.run([BIN/'vive', 'check', client], check=True)
    client.write_text(relay.replace('proc relay(%Lease', 'fn relay(xs:mutslice<word>').replace('mark(%Lease', 'mark(xs'))
    refused = subprocess.run([BIN/'vive', 'check', client], capture_output=True)
    assert refused.returncode == 1 and b'frame mismatch' in refused.stderr, refused


def copied_frame_authority(work):
    """A generated copy or loan must not hide where its input came from."""
    vendor = """pub frame Fee n:word
  expose n
pub proc keep(%Fee)
  return
pub frame Data data:bytes
pub proc retain(%Data)
  return
"""
    readers = """fn inspect(x:&word):word => word(x)
fn identity(x:word):word => x
fn total(x y:word):word => x +% y
fn bump(edit x:word)
  x +%= 1
fn next(edit x:word):word
  x +%= 1
  return x
"""
    header = 'pub proc relay(%Fee, out?:word) ok(=,out) err(=) !{spawn}\n'
    # The defining file can use an ordinary place in every form. Another file
    # can compute with an exposed word, but cannot lend or relabel its place.
    refused = {
        'loan': '  out = inspect(&n)\n',
        'alias': '  place p = n\n  out = inspect(&p)\n',
        'staged': '  saved := 0\n  invoke bump(n => saved)?\n  out = saved\n',
        'left arm': '  invoke parallel identity(n, a) | identity(1, b)?\n  out = a +% b\n',
        'right arm': '  invoke parallel identity(1, a) | identity(n, b)?\n  out = a +% b\n',
        'before an edit': '  y := 0\n  out = total(n, next(edit y))\n',
        'local worker': '  read := fn(x:&word):word => word(x)\n  out = read(&n)\n',
        'capture': '  read := fn():word => inspect(&n)\n  out = read()\n',
        'nested capture': '  outer := fn():word\n    inner := fn():word => inspect(&n)\n    return inner()\n  out = outer()\n',
        'captured alias': '  place p = n\n  read := fn():word => inspect(&p)\n  out = read()\n',
    }
    allowed = {
        'computed': '  out = identity(n +% 0)\n',
        'local copy': '  own := n\n  out = inspect(&own)\n',
        'shadowed': '  out = 0\n  read := fn(n:word):word => inspect(&n)\n  out = read(4)\n',
        'captured copy': '  read := fn():word\n    own := n\n    return inspect(&own)\n  out = read()\n',
        'computed arm': '  invoke parallel identity(n +% 0, a) | identity(1, b)?\n  out = a +% b\n',
    }
    (work / 'vendor.vive').write_text(vendor)
    client = work / 'client.vive'

    def check(source, error=None):
        client.write_text(source)
        result = subprocess.run([BIN/'vive', 'check', client], capture_output=True, text=True)
        assert result.returncode == (0 if error is None else 1) and (error or '') in result.stderr, (source, result)
        return result.stderr

    for case, body in refused.items():
        message = check('import vendor (Fee)\n' + readers + header + body, 'frame mismatch')
        assert 'S_FRAME_ORIGIN: [S-FRAME-001, semantic]' in message and 'S_SYNTAX' not in message, message
        if case in ('loan', 'alias', 'left arm', 'right arm', 'before an edit', 'nested capture'):
            line, text = next((i, row) for i, row in enumerate(client.read_text().splitlines(), 1)
                              if any(key in row for key in ('inspect(&', 'identity(n,', 'total(n,')))
            column = text.index('&') + 2 if '&' in text else text.index('(n,') + 2
            assert f'{client}:{line}:{column}: S_FRAME_ORIGIN:' in message, (case, message)
            assert 'Copy its value to a local' in message and 'vendor.vive:1: note:' in message, message
            reply = subprocess.run([BIN/'surfaceCompiler', 'check', client], capture_output=True, text=True)
            assert reply.returncode == 2, reply
            issue = json.loads(reply.stderr)['diagnostic']
            assert (issue['source'], issue['line'], issue['column']) == (str(client), line, column), issue
            assert (issue['code'], issue['rule'], issue['category']) == ('S_FRAME_ORIGIN', 'S-FRAME-001', 'semantic'), issue
            callee, supplier = issue['related']
            assert callee['source'] == str(client) and 'parameter' in callee['message'], issue
            assert supplier['source'] == str(work / 'vendor.vive') and supplier['line'] == 1, issue
            assert 'column' not in supplier and 'column' not in callee, issue
        check(vendor + readers + header + body)
    for body in allowed.values():
        check('import vendor (Fee)\n' + readers + header + body)

    # A protected spelling has a different physical name.
    (work / 'words.vive').write_text('pub frame Fee else:word\n  expose else\n')
    for body in ('  out = inspect(&`else`)\n', '  read := fn():word => inspect(&`else`)\n  out = read()\n'):
        check('import words (Fee)\n' + readers + header + body, 'frame mismatch')

    # Staging keeps an identity that the target requires.
    check('import vendor (Fee, keep)\npub proc relay(%Fee)\n  saved := 0\n  invoke keep(n => saved)?\n')

    # Naming the same member in one arm also keeps its slot and identity.
    for imported, member in [('Fee', 'n'), ('Fee as Rate', 'n'), ('Fee', 'p')]:
        frame = imported.split()[-1]
        alias = '  place p = n\n' if member == 'p' else ''
        for arms in (f'keep({member}) | noop()', f'noop() | keep({member})'):
            check(f'import vendor ({imported}, keep)\nfn noop()\n  return\n'
                  f'pub proc relay(%{frame}) !{{spawn}}\n{alias}  invoke parallel {arms}?\n')

    # Both arms may read one incoming view under its own frame.
    join = """proc raw in data:bytes ok = err =
  return ok
end
pub proc relay in %Data ok = err = !{spawn}
  parallel LEFT %Data | RIGHT %Data -> done bad bad bad bad
done:
  return ok
bad:
  return err
end
"""
    for left, right in [('retain', 'retain'), ('retain', 'raw'), ('raw', 'retain'), ('raw', 'raw')]:
        body = join.replace('LEFT', left).replace('RIGHT', right)
        check('import vendor (Data, retain)\n' + body, None if left == right == 'retain' else 'frame mismatch')
        check(vendor + body)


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
    run(edit_origins, resident_frame_authority, copied_frame_authority, forwarded_values, converted_calls,
        refusal_groups, returned_group_members, tuple_refusal, selector_shadowing)
