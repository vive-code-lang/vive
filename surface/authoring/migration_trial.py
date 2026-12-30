# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Exercise draft.522 -> draft.523 against a separately installed draft.522 compiler."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile


def require(condition, evidence):
    if not condition:
        raise AssertionError(evidence)


def disposer_preview(facade, invoke):
    grain = facade / 'grain'
    grain.mkdir(parents=True)
    # Both hooks change specialization. Only Grain reaches storage through
    # these exports. Empty slots need not run a disposer at runtime.
    hook = """fn {name}(x:word)
  fee := 0
  _:word := match x == 0
    true => rate(edit fee)
    false => u8(7)
  note(fee)"""
    supplier = f"""pub opaque record Grain dispose via close item:word
opaque record Flour dispose via sift item:word
extern c fn note(x:word) = grain_release
fn rate<T:integer>(edit fee:word):T
  fee = T.bit_width
  return T(5)
{hook.format(name='close')}
{hook.format(name='sift')}
fn reserve<S,T>():word
  let fixed:slots<S>
  slots.init fixed 1 ?
  drop fixed
  let other:slots<T>
  slots.init other 1 ?
  drop other
  return 19
pub record Choice derive copy forget
method choose<P,S,T>(out?:word) ok = out err =
bind choose<Choice,_,_> reserve
fn bypass():word => 19
bind choose<Choice,Flour,word> bypass
bind choose<Choice,Grain,Choice> bypass
bind choose<word,Flour,u8> bypass
pub fn forward<T>():word => reserve<Grain,T>()
pub fn selected<P>():word => choose<P,Grain,word>()
pub method permit<Q>(out?:word) ok = out err =
pub fn deferred<P,Q>():word => choose<P,Grain,Q>() +% permit<Q>()
pub policy fn approve<Q>():word => choose<Q,Flour,word>()
pub fn regulated<P,Q>():word => choose<P,Grain,Q>() +% approve<Q>()
pub resource Ticket id:word
method charge<P,S,T>(out?:word) ok = out err =
bind charge<Ticket,_,_> reserve
pub policy proc notify<Q>(value?:word) ok = value err =
  fault
end
pub proc hold<P,Q>(item:P,value?:word) ok = value err =
  call notify<Q> value ?
  drop value
  call charge<P,Grain,word> value ?
  return ok
end
opaque record Marker dispose via finish_marker item:word
fn finish_marker(x:word)
  note(x)
  fault()
fn idle():word
  using cells := slots.init<Marker>(1)
  return 1
pub proc retained<P>(item:P,value?:word) ok = value err =
  call idle value ?
  drop value
  call charge<P,Grain,word> value ?
  return ok
end
method small<P>(out?:word) ok = out err =
bind small<i8> bypass
pub fn narrow<P:integer>(x:P):word
  if x == 128
    return 0
  return small<P>() +% reserve<Flour,P>()
method large<P>(out?:word) ok = out err =
bind large<word> bypass
pub record Pair<T> repr C small:u8 big:T
pub fn padded<P>(data:view<Pair<P>>):word
  let raw:bytes
  view.open raw data 0 1 ?
  drop raw
  return large<P>() +% reserve<Flour,P>()
fn unsafe_leaf():word
  note(1)
  return 2
fn send<P>():word => 2
bind send<word> unsafe_leaf
bind send<Grain> bypass
pub fn blocked<P>():word
  isolated invoke send<P>(x)?
  return x +% large<P>() +% reserve<Flour,P>()
pub policy proc announce<Q,S>(value?:word) ok = value err =
  call reserve<S,word> value ?
  drop value
  fault
end
bind announce<Choice,Flour> bypass
fn later<Q>():word
  t := Ticket(1)
  match try announce<Q,Flour>()
    ok(x) =>
      unpack t n
      return x +% n
    err =>
      unpack t id
      return id
bind later<Choice> bypass
pub fn twice<Q>():word => announce<Q,Flour>() +% later<Q>()
pub fn hashed<P>(p:&P):word
  let h:word
  ref.hash(h, p)
  return h
pub policy fn cost<Q,P>(p:&P):word => hashed<P>(p)
pub fn double<Q,P>(p:&P):word
  let h:word
  ref.hash(h, p)
  return h +% cost<Q,P>(p) +% charge<P,Flour,word>()
pub interface Store<Item>
  fn prepare(self:&Self):word
pub fn associated<P,T>(p:&P):word
  _ := Store.prepare<P,T>(p)
  _ := Store.prepare<P,Grain>(p)
  return reserve<T,word>()
pub fn impossible<P>(p:&P):word
  _ := Store.prepare<P,u8>(p)
  _ := Store.prepare<P,word>(p)
  return reserve<Flour,word>()
pub fn overridden<P>():word => choose<P,Flour,word>()
fn relay<P>():word => choose<P,Flour,u8>()
bind relay<Choice> bypass
pub fn guarded<P>():word => relay<P>()
pub fn bounded<P:integer>():word => choose<P,Flour,u8>()
method finish<P,A,B>(out?:word) ok = out err =
fn done<A,B>():word => 19
bind finish<Grain,_,_> done
pub fn refined<P>():word
  let cells:slots<P>
  slots.init cells 1 ?
  drop cells
  return finish<P,word,word>()
pub fn routed<P>():word
  isolated invoke send<P>(x)?
  return x +% refined<P>()
pub fn occupied<P>():word
  permit[] invoke reserve<P,word>(x)?
  return x +% finish<P,word,word>() +% reserve<Flour,word>()
"""
    files = {
        facade / 'vive.toml': (b'[package]\nname="facade"\nversion="1"\nlanguage="1"\n'
                               b'[dependencies]\ngrain="grain"\n'),
        facade / 'lib.vive': b'pub import grain (forward)\n',
        grain / 'vive.toml': (b'[package]\nname="grain"\nversion="1"\nlanguage="1"\n'
                              b'[native]\ntrust=["grain@1/lib.vive"]\n'),
        grain / 'lib.vive': supplier.encode(),
    }
    for path, data in files.items():
        path.write_bytes(data)

    def check(package, expected):
        report = invoke('--preview', path=package, status=1)
        delta = report['comparison']
        require(report['status'] == 'changed' and report['spans'] == [], report)
        for field in ('changed_contracts', 'changed_effects', 'changed_providers'):
            require(not delta[field], report)
        require(delta['changed_workers'] == expected, report)
        for field in ('changed_steps', 'changed_direct_calls'):
            require(sorted(row['callers'] for row in delta[field]) == [[name] for name in expected], report)
        for row in delta['changed_direct_calls']:
            for side, ty in [('before', 'octet'), ('after', 'word')]:
                types = [call['types'] for call in row[side] if call['callee'] == 'grain@1/lib.vive::rate']
                require(types == [[ty]], row)
        for path, data in files.items():
            require(path.read_bytes() == data, path)
        return delta['changed_workers']

    close = 'grain@1/lib.vive::close'
    check(grain, [close, 'grain@1/lib.vive::sift'])
    workers = check(facade, [close])
    # Expose the open receiver without the direct path. The compatible
    # Choice implementation stores Grain, but the Flour override does not.
    exports = facade / 'lib.vive'
    files[exports] = b'pub import grain (Choice, selected, overridden)\n'
    exports.write_bytes(files[exports])
    check(facade, [close])
    # Clients can implement permit for their own nominal. Waiting for
    # that implementation must not hide the supplier's private close.
    files[exports] = b'pub import grain (Choice, deferred, permit)\n'
    exports.write_bytes(files[exports])
    check(facade, [close])
    # The installed default forces Q to Choice and bypasses storage.
    # A client override for its own Q can reach Grain instead.
    files[exports] = b'pub import grain (Choice, regulated, approve)\n'
    exports.write_bytes(files[exports])
    check(facade, [close])
    # A new nonfaulting notify can release hold's unwind obligation.
    # Replacing cost cannot bypass double's own key requirement.
    files[exports] = b'pub import grain (Ticket, hold, notify, cost, double)\n'
    exports.write_bytes(files[exports])
    check(facade, [close])
    # Only retained can select storage here. An implicit hook's status
    # is discarded. A literal, padding, isolation and a repeated policy
    # choice each independently exclude a change to sift.
    files[exports] = b'pub import grain (Ticket, retained, narrow, Pair, padded, blocked, announce, twice)\n'
    exports.write_bytes(files[exports])
    check(facade, [close])
    # Both paths require P = Grain. Dispatch to bypass erases that
    # argument, but reserving worker storage for it is not permitted.
    files[exports] = b'pub import grain (Grain, routed, occupied)\n'
    exports.write_bytes(files[exports])
    check(facade, [close])
    # One Store receiver must agree on Item at all call sites.
    files[exports] = b'pub import grain (Grain, Store, associated, impossible)\n'
    exports.write_bytes(files[exports])
    check(facade, [close])
    # Only finish fixes the caller's P to Grain. Neither an overridden
    # relay nor an integer receiver can use the Choice route to store Flour.
    files[exports] = b'pub import grain (Grain, Choice, guarded, bounded, refined)\n'
    exports.write_bytes(files[exports])
    check(facade, [close])
    return workers


def run(vive, previous, root):
    # System scratch can be under an alias such as /var on macOS.
    root = root.resolve(strict=True)
    project = root / 'work' / 'client'
    project.mkdir(parents=True)
    manifest = project / 'vive.toml'
    manifest.write_text('[package]\nname="prices"\nversion="1"\nlanguage="1"\n')
    source = project / 'lib.vive'
    proposal = root / 'review.json'
    edits = root / 'changes.json'
    options = ['--previous-sdk', previous, '--from', 'draft.522', '--to', 'draft.523']

    def invoke(*args, path=project, status=0, env=None):
        proc = subprocess.run([vive, 'migrate', path, *options, *args], env=env, capture_output=True, text=True)
        require(proc.returncode == status, (proc.args, proc.returncode, proc.stdout, proc.stderr))
        return json.loads(proc.stderr if status == 2 else proc.stdout)

    original = ('# café\r\nplaces: word\r\nsignature Pair text view pattern needle\r\n'
                'pub fn price ..Pair -> result => text +% view +% pattern +% needle\r\n').encode()
    source.write_bytes(original)
    alias = root / 'alias'
    alias.symlink_to(project.parent, target_is_directory=True)
    indirect = invoke('--preview', path=alias / 'client', status=2)
    require('direct package directory' in indirect['message'] and source.read_bytes() == original, indirect)
    report = invoke('--preview', env=dict(os.environ, TMPDIR=str(alias)))
    require(report['status'] == 'preview' and len(report['spans']) == 1, report)
    require(report['spans'][0]['text'] == '`view`' and source.read_bytes() == original, report['spans'])
    proposal.write_text(json.dumps(report))
    manifest.write_text(manifest.read_text() + '# moved\n')
    stale = invoke('--proposal', proposal, '--apply', status=2)
    require('changed' in stale['message'] and source.read_bytes() == original, stale)
    proposal.write_text(json.dumps(invoke()))
    applied = invoke('--proposal', proposal, '--apply')
    require(applied['status'] == 'applied' and source.read_bytes() == original.replace(
        b' view pattern', b' `view` pattern'), applied)
    repeated = invoke()
    require(repeated['spans'] == [], repeated)

    # Both versions parse. Only an instruction/slot comparison catches the narrower sum.
    body = 'pub fn amount(x:u8):word => word(x) +% 1\n'
    source.write_text(body)
    left = body.index('word(x)')
    span = dict(file='lib.vive', start=left, stop=left + len('word(x) +% 1'), before='word(x) +% 1', text='word(x +% u8(1))')
    edits.write_text(json.dumps([span]))
    changed = invoke('--edits', edits, status=1)
    require(changed['status'] == 'changed' and changed['comparison']['changed_steps'], changed)
    require(not changed['comparison']['changed_contracts'] and source.read_text() == body, changed)
    proposal.write_text(json.dumps(changed))
    blocked = invoke('--proposal', proposal, '--apply', status=2)
    require(blocked['status'] == 'rejected' and source.read_text() == body, blocked)
    span['text'] = '(word(x) +% 1)'
    edits.write_text(json.dumps([span]))
    approved = invoke('--edits', edits)
    proposal.write_text(json.dumps(approved))
    applied = invoke('--proposal', proposal, '--apply')
    require(applied['status'] == 'applied' and source.read_text() == body.replace(span['before'], span['text']), applied)

    # The private bodies and the public generic signature are unchanged.
    # Swapping their registrations changes price<u8>(0) from 2 to 3.
    dispatch = """pub fn price<T>(x:word):word => x
fn cheap(x:word):word => 2
fn steep(x:word):word => 3
bind price<u8> cheap
bind price<u16> steep
"""
    source.write_text(dispatch)
    swaps = []
    for old, new in [('cheap', 'steep'), ('steep', 'cheap')]:
        at = dispatch.rindex(old)
        swaps.append(dict(file='lib.vive', start=at, stop=at + len(old), before=old, text=new))
    edits.write_text(json.dumps(swaps))
    remapped = invoke('--edits', edits, status=1)
    comparison = remapped['comparison']
    require(remapped['status'] == 'changed' and not comparison['changed_contracts'], remapped)
    require('prices@1/lib.vive::price' in comparison['changed_workers'] and source.read_text() == dispatch, remapped)
    # Recheck even a proposal marked as successful by an older tool.
    proposal.write_text(json.dumps(dict(remapped, status='preview')))
    rechecked = invoke('--proposal', proposal, '--apply', status=1)
    require(rechecked['status'] == 'changed' and source.read_text() == dispatch, rechecked)

    # The generic code and type tuple are identical. Substituting the
    # new Cell layout changes price() from 2 to 4.
    layout = ('record Cell n:u16 derive copy forget\n'
              'fn width<T>():word => sizeof<T>()\n'
              'pub fn price():word => width<Cell>()\n')
    source.write_text(layout)
    start = layout.index('u16')
    edits.write_text(json.dumps([dict(file='lib.vive', start=start, stop=start + 3, before='u16', text='u32')]))
    resized = invoke('--edits', edits, '--preview', status=1)
    delta = resized['comparison']
    require(resized['status'] == 'changed' and delta['changed_workers'] == ['prices@1/lib.vive::price'], resized)
    require(not delta['changed_contracts'] and not delta['changed_steps'] and source.read_text() == layout, resized)
    proposal.write_text(json.dumps(dict(resized, status='preview')))
    blocked = invoke('--proposal', proposal, '--apply', status=1)
    require(blocked['status'] == 'changed' and source.read_text() == layout, blocked)

    # A suspected sign must not be silently rewritten into either meaning.
    ambiguous = 'pub fn contains(x:i8):bool => x in [5 -2, 9]\n'
    source.write_text(ambiguous)
    problem = invoke(status=2)
    require('ambiguous set member' in problem['message'] and source.read_text() == ambiguous, problem)
    disposer_workers = disposer_preview(root / 'facade', invoke)
    return dict(status='passed', source=report['source'], target=report['target'],
                previous=report['previous'], compiler=report['compiler'],
                changed_workers=changed['comparison']['changed_workers'],
                remapped_workers=comparison['changed_workers'], layout_workers=delta['changed_workers'],
                disposer_workers=disposer_workers)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vive', type=Path, required=True)
    parser.add_argument('--previous-sdk', type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(run(args.vive, args.previous_sdk, Path(directory))))
