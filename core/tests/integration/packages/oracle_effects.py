"""Observe effect, storage, nominal type and task obligations on both exits."""
import ctypes
import json

from check import ROOT, invoke, run
from mixed_oracle import ORACLE, WORD, module, observe


def effects(tmp):
    fixtures=ROOT/'surface/tests/effects/imported-bounds'
    cases=json.loads((ORACLE/'CASES.json').read_text())['reused_effect_bounds']['cases']
    project=tmp/'effects'
    project.mkdir()
    for case in cases:
        src={n:(fixtures/n).read_text() for n in ('lib.vive','entry.vive')}
        for patch in case['patches']:
            path=patch['path']
            if 'append' in patch:
                src[path]+=patch['append']
            else:
                assert patch['old'] in src[path]
                src[path]=src[path].replace(patch['old'],patch['new'])
        for name,text in src.items():
            (project/name).write_text(text)
        for expectation in case['checks']:
            manifest='[package]\nlanguage="1"\nname="effects"\nversion="1"\n'+module('lib',surface=['lib.vive'])
            if expectation['source']=='entry.vive':
                manifest+=module('entry',surface=['entry.vive'])
            (project/'vive.toml').write_text(manifest)
            invoke(project, tmp/'effect-cache', 'check', error=expectation['expected'].get('diagnostic'))
    print('Imported effects: five existing cases in both entry contexts.')


def places(tmp):
    p=tmp/'places';p.mkdir()
    for label in ('pairs','bytes'):
        (p/(label+'-api.vive')).write_text('module '+label+';\npub domain W=0..18446744073709551615;\n'+(
            'pub record Pair { left:W; right:W; }\nswap(p:Pair)->Pair;\npub first(a:W,b:W)->W;'
            if label=='pairs' else 'write(edit input:Bytes,value:W)->Bool;\npub store(edit input:Bytes,value:W)->Bool;'))
    (p/'pairs.vive').write_text('module pairs; implements first(a,b) { p:=Pair(a,b); q:=swap(p); return q.left; }')
    (p/'pairs-core.vive').write_text('implements swap in a b x? y?\n  set x b\n  set y a\n  return ok\nend')
    (p/'bytes.vive').write_text('module bytes; implements store(input,value) { return write(input,value); }')
    (p/'bytes-core.vive').write_text('implements write in input value out?\n  bytes.write input 0 u8 value ?\n'
        '  bytes.write input 1 u8 value ?\n  set out 1\n  return ok\nend')
    # A rooted loan has the same origin obligations inside a named package.
    loan='''record Box val:word
proc choose in left:ref<Box> right:ref<Box> out?:ref<word>@left ok = out err =
  ref.field out left val
  return ok
end
'''
    (p/'loan.vive').write_text(loan)
    projects=''.join(module(label,interface=label+'-api.vive',core=[label+'-core.vive'],surface=[label+'.vive'])
                     for label in ('pairs','bytes'))
    (p/'vive.toml').write_text('[package]\nlanguage="1"\nname="places"\nversion="1"\n'+projects+module('loans',core=['loan.vive'])+
        '[exports]\n"pairs.first"="vive_first"\n"bytes.store"="vive_store"\n')
    cache, out = tmp / 'places-cache', p / 'places.so'
    invoke(p, cache, 'build', '-o', out)
    lib=ctypes.CDLL(str(out))
    observe(p,cache,lib.vive_first,'pairs.first',[4,9],[9],[9])
    obs = invoke(p, cache, 'run', '--entry', 'bytes.store', '--inputs', 'hex:0000', '17')
    assert obs==dict(status='ok',result=1,mutableBytes=[[17,17]]),obs
    refused = invoke(p, cache, 'run', '--entry', 'bytes.store', '--inputs', 'hex:00', '17')
    assert refused==dict(status='err',result=None,mutableBytes=[[17]]),refused
    fn=lib.vive_store
    fn.argtypes=[ctypes.c_void_p,ctypes.c_size_t,WORD,ctypes.POINTER(WORD)];fn.restype=ctypes.c_bool
    for size,ok,expected in [(1,False,[17,99]),(2,True,[17,17])]:
        data=(ctypes.c_ubyte*2)(0,99);v=WORD(43)
        assert fn(data,size,17,ctypes.byref(v))==ok and list(data)==expected
        assert v.value==(1 if ok else 43)
    (p/'loan.vive').write_text(loan.replace('ref.field out left','ref.field out right'))
    invoke(p, cache, 'check', error="must derive from 'left'")
    print('Record leaves, visible writes on refusal, and returned-loan origins passed.')


def shared_nominal(tmp):
    library, caller = tmp/'nominals', tmp/'nominal-client'
    library.mkdir()
    caller.mkdir()
    (library/'types.vive').write_text('module ids; pub domain Id=0..5;')
    (library/'api.vive').write_text(
        'module identity; import ids as local; pub identity(x:local.Id)->local.Id;')
    (library/'body.vive').write_text('implements identity in x out?\n  set out x\n  return ok\nend')
    (library/'vive.toml').write_text('[package]\nlanguage="1"\nname="identity"\nversion="1"\n'
        +module('ids',interface='types.vive')+module('identity',interface='api.vive',core=['body.vive']))
    (caller/'client.vive').write_text('module client; import ids as source; import identity as api; '
        'pub use(x:source.Id)->source.Id { return api.identity(x); }')
    base='[package]\nlanguage="1"\nname="client"\nversion="1"\n'+module('client',surface=['client.vive'])
    base+='[exports]\n"client.use"="vive_identity"\n[dependencies]\nidentity='
    cache=tmp/'nominal-cache'
    archive=tmp/'identity.vpkg'
    invoke(library, cache, 'pack', '-o', archive)
    for label,dep in [('source','{path="../nominals"}'),('object','{artifact="../identity.vpkg"}'),
                      ('forwarded','{artifact="../identity.vpkg"}')]:
        if label=='forwarded':
            (caller/'client.vive').write_text('module client; import identity as api; pub use = api.identity();')
        (caller/'vive.toml').write_text(base+dep+'\n')
        out=caller/(label+'.so')
        invoke(caller, cache, 'build', '-o', out)
        use=ctypes.CDLL(str(out)).vive_identity
        use.argtypes=[WORD,ctypes.POINTER(WORD)]; use.restype=ctypes.c_bool
        answer=WORD(99)
        assert use(4,ctypes.byref(answer)) and answer.value==4
        assert not use(6,ctypes.byref(answer)) and answer.value==4
    # Host words have no static domain. The defining language must not change
    # rejection or publish an output when a raw host input violates the API.
    (library/'source.vive').write_text('module identity; implements identity(x) { return x; }')
    base=(library/'vive.toml').read_text()
    for dialect in ('core','surface'):
        sources=base if dialect=='core' else base.replace('core=["body.vive"]\nsurface=[]',
                                                          'core=[]\nsurface=["source.vive"]')
        (library/'vive.toml').write_text(sources+'[exports]\n"identity.identity"="vive_checked_id"\n')
        out=library/(dialect+'.so')
        invoke(library, cache, 'build', '-o', out)
        fn=ctypes.CDLL(str(out)).vive_checked_id
        observe(library,cache,fn,'identity.identity',[6],None,[987654321])
    # The active constructor determines which lanes may contain a payload at the host ABI.
    (library/'source.vive').write_text('module identity; import ids as source; implements identity(x) { return x; } '
        'pub sum Choice { Value(source.Id), Empty } pub active(x:Choice)->Bool { '
        'match x { Value(y) => {return true;} Empty => {return false;} } }')
    (library/'vive.toml').write_text((library/'vive.toml').read_text() + '"identity.active"="vive_active"\n')
    out = library / 'padded.so'
    invoke(library, cache, 'build', '-o', out)
    fn=ctypes.CDLL(str(out)).vive_active
    for args,word in [([0,4],1),([1,0],0),([1,4],None)]:
        observe(library,cache,fn,'identity.active',args,None if word is None else [word],[987654321 if word is None else word])
    print('Aliased nominal types agree across a source and an object-only package.')


def task_exits(tmp):
    pkg=tmp/'tasks'
    pkg.mkdir()
    base=(ROOT/'surface/tests/concurrency/scalar-pair/source.vive').read_text().replace('module scalar_pair_candidate;','module tasks;')
    source=base.replace(
        'left(n:Wide,seed:Wide)->Wide { return Wide(Small(n))+seed; }',
        '''implements classify(n) { if n == 0 { return Low(n); } return High(n); }
left(n:Wide,seed:Wide)->Wide {
    match classify(n) { Low(v)=>{return v+seed;} High(v)=>{return v+seed+1;} }
}''')
    (pkg/'tasks.vive').write_text(source)
    (pkg/'api.vive').write_text('module tasks; sum Class { Low(Wide), High(Wide) } '
        'classify(n:Wide)->Class exits ok(v)=Low(v),err(w)=High(w);')
    (pkg/'vive.toml').write_text('[package]\nlanguage="1"\nname="tasks"\nversion="1"\n'
        +module('tasks',interface='api.vive',surface=['tasks.vive'])+'[exports]\n"tasks.run"="vive_tasks"\n')
    cache=tmp/'task-cache'
    out=pkg/'tasks.so'
    invoke(pkg, cache, 'build', '-o', out)
    run=ctypes.CDLL(str(out)).vive_tasks
    for args,words in [([0,2,1],[0,5]),([2,0,1],[0,6])]:
        observe(pkg,cache,run,'tasks.run',args,words,words)
    (pkg/'tasks.vive').write_text(source.replace('return High(n);','return High(n+1);'))
    invoke(pkg, cache, 'check', error='can trap')
    # A split result is application data even when its producer is the child itself.
    direct=base.replace('right(m:Wide,seed:Wide)->Wide { return Wide(Small(m))+seed+1; }',
        'implements classify(n) { if n == 0 { return Low(n); } return High(n); }').replace('right(m,seed)','classify(m)')
    (pkg/'tasks.vive').write_text(direct.replace('return Ok(foreground+background);',
        'match background { Low(v)=>{return Ok(foreground+v);} High(v)=>{return Ok(foreground+v+1);} }'))
    out=pkg/'direct.so'
    invoke(pkg, cache, 'build', '-o', out)
    run=ctypes.CDLL(str(out)).vive_tasks
    for args,words in [([1,0,2],[0,3]),([1,2,2],[0,6]),([6,0,0],None)]:
        observe(pkg,cache,run,'tasks.run',args,words,words or [987654321,987654322])
    print('Task workers preserve both direct and transitive shared exits and refuse genuine failure.')


if __name__ == "__main__":
    run(effects, places, shared_nominal, task_exits)
