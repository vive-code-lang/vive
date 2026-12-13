"""Observe effect, storage, nominal type and task obligations on both exits."""
import ctypes
import json
import shutil

from check import HERE, invoke, run
from mixed_oracle import ORACLE, WORD, module, observe


def effects(tmp):
    cases = json.loads((ORACLE / 'CASES.json').read_text())['reused_effect_bounds']['cases']
    project = tmp / 'effects'
    project.mkdir()
    leaf = 'pub domain N = 0..=7\npub fn leaf(x:N):N !{spawn} => x\n'
    relay = 'pub fn relay(x:N):N !{spawn} => leaf(x)?\n'
    entry = 'import lib\npub fn run(x:lib.N):lib.N !{spawn} => lib.relay(x)?\n'
    wrapper = 'fn relay(x:N):N => leaf(x)?\npub fn wrapper(x:N):N !{spawn} => relay(x)?\n'
    scenarios = [
        (relay.replace(' !{spawn}', ''), entry),
        (relay, entry),
        (wrapper, entry.replace('lib.relay', 'lib.wrapper')),
        (relay.replace('!{spawn}', '!{}'), entry),
        (relay, entry.replace(' !{spawn}', '')),
    ]
    for case, (worker, caller) in zip(cases, scenarios, strict=True):
        (project / 'lib.vive').write_text(leaf + worker)
        (project / 'entry.vive').write_text(caller)
        for expectation in case['checks']:
            manifest = '[package]\nlanguage="1"\nname="effects"\nversion="1"\n' + module('lib','lib.vive')
            if expectation['source'] == 'entry.vive':
                manifest += module('entry','entry.vive')
            (project / 'vive.toml').write_text(manifest)
            invoke(project, tmp / 'effect-cache', 'check', error=expectation['expected'].get('diagnostic'))
    print('Imported effect bounds passed in both entry contexts.')


def places(tmp):
    p = tmp / 'places'
    p.mkdir()
    (p / 'api.vive').write_text("""pub record Pair left right:word derive copy forget
fn swap(val item:Pair):Pair
fn write(edit input:mutbytes value:word):bool
""")
    (p / 'caller.vive').write_text("""pub fn first(a b:word):word
  swapped := swap(Pair(a,b))?
  return swapped.left
pub fn store(edit input:mutbytes value:word):bool
  return write(edit input,value)?
""")
    (p / 'core.vive').write_text("""implements swap in item out?
  locals copy:Pair x:word y:word
  dup copy item
  unpack copy x y
  pack out y x
  return ok
end
implements write in input value out?
  bytes.write input 0 u8 value ?
  bytes.write input 1 u8 value ?
  bool-set out true
  return ok
end
""")
    loan = """record Box val:word
proc choose in left:ref<Box> right:ref<Box> out?:ref<word>@left ok = out err =
  ref.field out left val
  return ok
end
"""
    (p / 'loan.vive').write_text(loan)
    (p / 'vive.toml').write_text('[package]\nlanguage="1"\nname="places"\nversion="1"\n'
        + module('places','core.vive','caller.vive',interface='api.vive') + module('loans','loan.vive')
        + '[exports]\n"places.first"="vive_first"\n"places.store"="vive_store"\n')
    cache, out = tmp / 'places-cache', p / 'places.so'
    invoke(p, cache, 'build', '-o', out)
    lib = ctypes.CDLL(str(out))
    observe(p,cache,lib.vive_first,'places.first',[4,9],[9],[9])
    fn = lib.vive_store
    fn.argtypes = [ctypes.c_void_p,ctypes.c_size_t,WORD,ctypes.POINTER(WORD)]
    fn.restype = ctypes.c_bool
    for size, ok, expected in [(1, False, [17,99]), (2, True, [17,17])]:
        data = (ctypes.c_ubyte*2)(0,99)
        v = WORD(43)
        ref = invoke(p, cache, 'run', '--entry', 'places.store', '--inputs', 'hex:'+'00'*size, '17')
        assert ref == dict(status='ok' if ok else 'err', result=True if ok else None,
                           mutableBytes=[expected[:size]]), ref
        assert fn(data,size,17,ctypes.byref(v)) == ok and list(data) == expected
        assert v.value == (1 if ok else 43)
    (p / 'loan.vive').write_text(loan.replace('ref.field out left','ref.field out right'))
    invoke(p, cache, 'check', error="must derive from 'left'")
    print('Typed record, visible writes on refusal and returned-loan origins passed.')


def shared_nominal(tmp):
    library, caller = tmp/'nominals', tmp/'nominal-client'
    library.mkdir()
    caller.mkdir()
    (library / 'types.vive').write_text('pub domain Id = 0..=5\n')
    (library / 'api.vive').write_text('import ids as local\npub fn identity(x:local.Id):local.Id\n')
    (library / 'body.vive').write_text('implements identity in x out?\n  dup out x\n  return ok\nend\n')
    manifest = ('[package]\nlanguage="1"\nname="identity"\nversion="1"\n'
        + module('ids','types.vive') + module('identity','body.vive',interface='api.vive'))
    (library / 'vive.toml').write_text(manifest)
    (caller / 'client.vive').write_text('import identity.ids as source\nimport identity.identity as api\n'
                                       'pub fn use(x:source.Id):source.Id => api.identity(x)?\n')
    base = ('[package]\nlanguage="1"\nname="client"\nversion="1"\n' + module('client','client.vive')
            + '[exports]\n"client.use"="vive_identity"\n[dependencies]\nidentity=')
    cache, archive = tmp / 'nominal-cache', tmp / 'identity.vpkg'
    invoke(library, cache, 'pack', '-o', archive)
    for label, dep in [('source','{path="../nominals"}'), ('object','{artifact="../identity.vpkg"}'),
                       ('forwarded','{artifact="../identity.vpkg"}')]:
        if label == 'forwarded':
            (caller / 'client.vive').write_text('pub import identity.identity (identity as use)\n')
        (caller / 'vive.toml').write_text(base + dep + '\n')
        out = caller / (label+'.so')
        invoke(caller, cache, 'build', '-o', out)
        use = ctypes.CDLL(str(out)).vive_identity
        use.argtypes = [WORD,ctypes.POINTER(WORD)]
        use.restype = ctypes.c_bool
        answer = WORD(99)
        assert use(4,ctypes.byref(answer)) and answer.value == 4
        assert not use(6,ctypes.byref(answer)) and answer.value == 4

    # Both body languages check a host word before publishing a result.
    (library / 'vive.toml').write_text(manifest + '[exports]\n"identity.identity"="vive_checked_id"\n')
    for dialect in ('core','surface'):
        if dialect == 'surface':
            (library / 'body.vive').write_text('implements identity(x)\n  return x\n')
        out = library / (dialect+'.so')
        invoke(library, cache, 'build', '-o', out)
        invoke(library, cache, 'run', '--entry', 'identity.identity', '--inputs', '6', error='S_INPUT')
        fn = ctypes.CDLL(str(out)).vive_checked_id
        fn.restype = ctypes.c_bool
        value = WORD(987654321)
        assert not fn(WORD(6),ctypes.byref(value)) and value.value == 987654321

    (library / 'body.vive').write_text("""import ids as source
implements identity(x)
  return x
pub variant Choice = Value id:source.Id | Empty derive copy forget
pub fn active(val x:Choice):bool
  match x
    Value(y) => return true
    Empty => return false

# The original native consumer passes two words, including zero for an empty payload.
pub fn active_words(tag payload:word):bool
  if tag == Choice::Value
    return active(Value(source.Id(payload)))?
  guard tag == Choice::Empty && payload == 0
  return active(Empty())?
""")
    config = library / 'vive.toml'
    config.write_text(config.read_text() + '"identity.active_words"="vive_active"\n')
    out = library / 'choice.so'
    invoke(library, cache, 'build', '-o', out)
    active = ctypes.CDLL(str(out)).vive_active
    for args, expected in [([0,4],[1]), ([1,0],[0]), ([1,4],None)]:
        observe(library, cache, active, 'identity.active_words', args, expected, expected or [987654321])
    for name, payload, expected in [('Value',[4],True),('Empty',[],False),('Empty',[4],None)]:
        item = json.dumps(dict(tag=name,payload=payload))
        ref = invoke(library, cache, 'run', '--entry', 'identity.active', '--inputs', item,
                     error='S_INPUT' if expected is None else None)
        if expected is not None:
            assert ref['result'] is expected, ref
    print('Aliased nominal types agree across source and object-only packages.')


def task_exits(tmp):
    pkg = tmp / 'tasks'
    shutil.copytree(HERE / 'scopes', pkg)
    cache, out = tmp/'task-cache', pkg/'tasks.so'
    invoke(pkg, cache, 'build', '-o', out)
    lib = ctypes.CDLL(str(out))
    for args, words in [([0,2,1],[0,5]), ([2,0,1],[0,6]), ([0,6,1],None)]:
        observe(pkg, cache, lib.vive_run, 'tasks.run', args, words, words or [987654321,987654322])
    for args, words in [([1,0,2],[0,3]), ([1,2,2],[0,6]), ([6,0,0],None)]:
        observe(pkg, cache, lib.vive_direct, 'tasks.direct', args, words, words or [987654321,987654322])
    source = pkg / 'tasks.vive'
    source.write_text(source.read_text().replace('  fail n\n', '  fail n + 1\n'))
    invoke(pkg, cache, 'check', error="'other' is not definitely live")
    print('Joined workers preserve application outcomes and propagate worker refusal.')


if __name__ == "__main__":
    run(effects, places, shared_nominal, task_exits)
