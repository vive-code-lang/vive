"""Replay Shahzad's independent histories and negative cases through normal package entry points."""
import csv
import ctypes
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parent))
from mixed_check import ROOT, command

ORACLE = ROOT/'surface/tests/package-interop/independent'
WORD = ctypes.c_uint64


def module(name, *, interface=None, core=(), surface=()):
    row = f'[[module]]\nname={json.dumps(name)}\n'
    if interface:
        row += 'interface='+json.dumps(interface)+'\n'
    return row+'core='+json.dumps(core)+'\nsurface='+json.dumps(surface)+'\n'


def observe(pkg, cache, native, name, inputs, expected, sentinels):
    ref = command('run',pkg,cache,'--entry',name,'--inputs',*map(str,inputs))
    words = expected if expected is not None else []
    assert ref == dict(status='ok' if expected is not None else 'err',
                       result=(words[0] if len(words)==1 else expected)), (name,inputs,ref)
    native.argtypes = [WORD]*len(inputs)+[ctypes.POINTER(WORD)]*len(sentinels)
    native.restype = ctypes.c_bool
    out = [WORD(987654321+i) for i in range(len(sentinels))]
    assert native(*inputs,*(ctypes.byref(x) for x in out)) == (expected is not None)
    assert [x.value for x in out] == sentinels,(name,inputs)


def independent(tmp):
    p = tmp/'receiver'
    p.mkdir()
    doc=json.loads((ORACLE/'CASES.json').read_text())
    for file in ('api.vive','policy.vive'):
        shutil.copy(ORACLE/file,p/file)
    mutate=p/'poke.vive'
    original='''implements poke in a b out?
  locals tens:word total:word
  set a 7
  mul tens a 10
  add total tens b
  le total 99 ?
  set out total
  return ok
end
'''
    mutate.write_text(original)
    for name in ('p','q'):
        (p/(name+'.vive')).write_text(f'module {name}; pub domain Small=0..2;')
    cast='module casts; import p; import q; pub nominal_cast(x:p.Small)->q.Small { return q.Small(x); }'
    (p/'cast.vive').write_text(cast)
    entries={r['entry'] for r in doc['runtime_cases']}
    qualify=lambda n: ('casts.' if n=='nominal_cast' else 'probe.')+n
    main='[package]\nname="receiver"\nversion="1"\n'
    modules=(module('p',interface='p.vive')+module('q',interface='q.vive')+
             module('casts',surface=['cast.vive'])+module('probe',interface='api.vive',core=['poke.vive'],surface=['policy.vive']))
    (p/'vive.toml').write_text(main+modules+'[exports]\n'+''.join(f'"{qualify(n)}"="vive_{n}"\n' for n in sorted(entries)))
    cache=tmp/'receiver-cache'
    out=p/'oracle.so'
    command('build',p,cache,'-o',out)
    lib=ctypes.CDLL(str(out))
    for row in doc['runtime_cases']:
        name=row['entry']; e=row['expected']
        observe(p,cache,getattr(lib,'vive_'+name),qualify(name),list(map(int,row['semantic_inputs'])),
                e['words'] if e['Core_ok'] else None,e['pointer_words'])
    policy=p/'policy.vive'
    body=policy.read_text()
    mutation=doc['static_obligations'][0]['variant']
    policy.write_text(body.replace(mutation['old'],mutation['new']))
    command('check',p,cache,error='can trap')
    policy.write_text(body)
    (p/'cast.vive').write_text(cast.replace('q.Small(x)','x'))
    command('check',p,cache,error='incompatible contracts')
    (p/'cast.vive').write_text(cast)
    policy.write_text(body+'\nhidden(x:N)->N { return x; }\n')
    (p/'cast.vive').write_text('module casts; import probe; pub nominal_cast(x:probe.N)->probe.N { return probe.hidden(x); }')
    line = len(policy.read_text().splitlines())
    command('check',p,cache,error=f"'probe.hidden' is private to its module (declared at policy.vive:{line}:1)")
    policy.write_text(body)
    (p/'cast.vive').write_text(cast)

    api=p/'api.vive'
    api.write_text(api.read_text()+'\nsum CheckedBit { Good(Bool), Bad(Code) }\n'
        'rawbit(raw:Word)->CheckedBit exits ok(v)=Good(v), err(e)=Bad(e);\n')
    for instructions,message in [
        ('set v 2\n  return ok','cannot establish ok word'),
        ('set v raw\n  return ok','cannot establish ok word'),
        ('return err','live')]:
        mutate.write_text(original+'\nimplements rawbit in raw v? e?\n  '+instructions+'\nend\n')
        command('check',p,cache,error=message)
    mutate.write_text(original)
    api.write_text(api.read_text().split('\nsum CheckedBit')[0])
    # A pure Core signature and an empty write footprint do not prove an
    # eligible closed Surface task body.
    task=(ROOT/'surface/tests/concurrency/scalar-pair/source.vive').read_text()
    (p/'task.vive').write_text(task.replace('module scalar_pair_candidate;','module tasks;')
        .replace('right(m:Wide,seed:Wide)->Wide { return Wide(Small(m))+seed+1; }',''))
    (p/'task-api.vive').write_text('module tasks; right(m:Wide,seed:Wide)->Wide;')
    (p/'task-core.vive').write_text('implements right in m seed out?\n  set out 0\n  return ok\nend\n')
    (p/'vive.toml').write_text(main+module('tasks',interface='task-api.vive',core=['task-core.vive'],surface=['task.vive']))
    command('check',p,cache,error='closed Source')
    print('Independent receiver: 12 Reference and 12 native pointer results, seven static obligations.')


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
            manifest='[package]\nname="effects"\nversion="1"\n'+module('lib',surface=['lib.vive'])
            if expectation['source']=='entry.vive':
                manifest+=module('entry',surface=['entry.vive'])
            (project/'vive.toml').write_text(manifest)
            command('check',project,tmp/'effect-cache',error=expectation['expected'].get('diagnostic'))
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
    (p/'vive.toml').write_text('[package]\nname="places"\nversion="1"\n'+projects+module('loans',core=['loan.vive'])+
        '[exports]\n"pairs.first"="vive_first"\n"bytes.store"="vive_store"\n')
    cache=tmp/'places-cache';out=p/'places.so';command('build',p,cache,'-o',out)
    lib=ctypes.CDLL(str(out))
    observe(p,cache,lib.vive_first,'pairs.first',[4,9],[9],[9])
    obs=command('run',p,cache,'--entry','bytes.store','--inputs','hex:0000','17')
    assert obs==dict(status='ok',result=1,mutableBytes=[[17,17]]),obs
    refused=command('run',p,cache,'--entry','bytes.store','--inputs','hex:00','17')
    assert refused==dict(status='err',result=None,mutableBytes=[[17]]),refused
    fn=lib.vive_store
    fn.argtypes=[ctypes.c_void_p,ctypes.c_size_t,WORD,ctypes.POINTER(WORD)];fn.restype=ctypes.c_bool
    for size,ok,expected in [(1,False,[17,99]),(2,True,[17,17])]:
        data=(ctypes.c_ubyte*2)(0,99);v=WORD(43)
        assert fn(data,size,17,ctypes.byref(v))==ok and list(data)==expected
        assert v.value==(1 if ok else 43)
    (p/'loan.vive').write_text(loan.replace('ref.field out left','ref.field out right'))
    command('check',p,cache,error="must derive from 'left'")
    print('Record leaves, visible writes on refusal, and returned-loan origins passed.')


def shared_nominal(tmp):
    library, caller = tmp/'nominals', tmp/'nominal-client'
    library.mkdir()
    caller.mkdir()
    (library/'types.vive').write_text('module ids; pub domain Id=0..5;')
    (library/'api.vive').write_text(
        'module identity; import ids as local; pub identity(x:local.Id)->local.Id;')
    (library/'body.vive').write_text('implements identity in x out?\n  set out x\n  return ok\nend')
    (library/'vive.toml').write_text('[package]\nname="identity"\nversion="1"\n'
        +module('ids',interface='types.vive')+module('identity',interface='api.vive',core=['body.vive']))
    (caller/'client.vive').write_text('module client; import ids as source; import identity as api; '
        'pub use(x:source.Id)->source.Id { return api.identity(x); }')
    base='[package]\nname="client"\nversion="1"\n'+module('client',surface=['client.vive'])
    base+='[exports]\n"client.use"="vive_identity"\n[dependencies]\nidentity='
    cache=tmp/'nominal-cache'
    archive=tmp/'identity.vpkg'
    command('pack',library,cache,'-o',archive)
    for label,dep in [('source','{path="../nominals"}'),('object','{artifact="../identity.vpkg"}'),
                      ('forwarded','{artifact="../identity.vpkg"}')]:
        if label=='forwarded':
            (caller/'client.vive').write_text('module client; import identity as api; pub use = api.identity();')
        (caller/'vive.toml').write_text(base+dep+'\n')
        out=caller/(label+'.so')
        command('build',caller,cache,'-o',out)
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
        command('build',library,cache,'-o',out)
        fn=ctypes.CDLL(str(out)).vive_checked_id
        observe(library,cache,fn,'identity.identity',[6],None,[987654321])
    # The active constructor determines which lanes may contain a payload at the host ABI.
    (library/'source.vive').write_text('module identity; import ids as source; implements identity(x) { return x; } '
        'pub sum Choice { Value(source.Id), Empty } pub active(x:Choice)->Bool { '
        'match x { Value(y) => {return true;} Empty => {return false;} } }')
    (library/'vive.toml').write_text((library/'vive.toml').read_text() + '"identity.active"="vive_active"\n')
    out=library/'padded.so'; command('build',library,cache,'-o',out)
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
    (pkg/'vive.toml').write_text('[package]\nname="tasks"\nversion="1"\n'
        +module('tasks',interface='api.vive',surface=['tasks.vive'])+'[exports]\n"tasks.run"="vive_tasks"\n')
    cache=tmp/'task-cache'
    out=pkg/'tasks.so'
    command('build',pkg,cache,'-o',out)
    run=ctypes.CDLL(str(out)).vive_tasks
    for args,words in [([0,2,1],[0,5]),([2,0,1],[0,6])]:
        observe(pkg,cache,run,'tasks.run',args,words,words)
    (pkg/'tasks.vive').write_text(source.replace('return High(n);','return High(n+1);'))
    command('check',pkg,cache,error='can trap')
    # A split result is application data even when its producer is the child itself.
    direct=base.replace('right(m:Wide,seed:Wide)->Wide { return Wide(Small(m))+seed+1; }',
        'implements classify(n) { if n == 0 { return Low(n); } return High(n); }').replace('right(m,seed)','classify(m)')
    (pkg/'tasks.vive').write_text(direct.replace('return Ok(foreground+background);',
        'match background { Low(v)=>{return Ok(foreground+v);} High(v)=>{return Ok(foreground+v+1);} }'))
    out=pkg/'direct.so'
    command('build',pkg,cache,'-o',out)
    run=ctypes.CDLL(str(out)).vive_tasks
    for args,words in [([1,0,2],[0,3]),([1,2,2],[0,6]),([6,0,0],None)]:
        observe(pkg,cache,run,'tasks.run',args,words,words or [987654321,987654322])
    print('Task workers preserve both direct and transitive shared exits and refuse genuine failure.')


def word_window(tmp):
    pkg=tmp/'window'
    pkg.mkdir()
    (pkg/'api.vive').write_text('module window; domain I=0..4294967295; sum Seen { Value(I), Empty } '
        'inspect(view data:Words)->Seen exits ok(x)=Value(x),err()=Empty; '
        'pub run(view data:Words,first:I,last:I)->Bool;')
    (pkg/'core.vive').write_text('implements inspect in data x?\n  locals n:word\n  span.len n data\n'
        '  eq n 0 -> empty ready\nready:\n  set x 1\n  return ok\nempty:\n  return err\nend')
    (pkg/'source.vive').write_text('module window; implements run(data,first,last) { '
        'match inspect(data[first..last]) { Value(x)=>{return true;} Empty=>{return false;} } }')
    (pkg/'vive.toml').write_text('[package]\nname="windows"\nversion="1"\n'
        +module('window',interface='api.vive',core=['core.vive'],surface=['source.vive'])
        +'[exports]\n"window.run"="vive_window"\n')
    cache=tmp/'window-cache'
    out=pkg/'window.so'
    command('build',pkg,cache,'-o',out)
    run=ctypes.CDLL(str(out)).vive_window
    run.argtypes=[ctypes.POINTER(WORD),ctypes.c_size_t,WORD,WORD,ctypes.POINTER(WORD)]
    run.restype=ctypes.c_bool
    data=(WORD*3)(10,20,30)
    for first,last,expected in [(1,3,1),(2,2,0),(2,1,None),(0,4,None)]:
        ref=command('run',pkg,cache,'--entry','window.run','--inputs','span:10,20,30',str(first),str(last))
        assert ref==dict(status='err' if expected is None else 'ok',result=expected)
        result=WORD(99)
        assert run(data,len(data),first,last,ctypes.byref(result))==(expected is not None)
        assert result.value==(99 if expected is None else expected)
    print('Word subviews preserve both callee exits and the earlier window-bounds failure.')


def copy_core_sources(source, dest):
    if dest.exists():
        return
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy(source,dest)
    for dep in re.findall(r'^import (\S+\.vive)$',dest.read_text(),re.M):
        copy_core_sources(source.parent/dep,dest.parent/dep)


def utf8(tmp):
    pkg=tmp/'utf8'
    copy_core_sources(ROOT/'core/std/utf8.vive',pkg/'std/utf8.vive')
    (pkg/'api.vive').write_text('module text; domain Word=0..18446744073709551615; '
        'sum Scan { Ok(Word), Err(Word,Word) } '
        'scan(view src:Bytes)->Scan exits ok(valid)=Ok(valid),err(valid,error)=Err(valid,error); '
        'pub valid(view input:Bytes)->Bool;')
    (pkg/'scan.vive').write_text('implements scan in src valid? error?\n'
        '  call utf8_validate src valid error -> yes no\nyes:\n  return ok\nno:\n  return err\nend')
    (pkg/'policy.vive').write_text('module text; implements valid(input) { '
        'match scan(input) { Ok(_) => { return true; } Err(_,_) => { return false; } } }')
    (pkg/'policy-core.vive').write_text('implements valid in input answer?\n  locals size?:word error?:word\n'
        '  call scan input size error -> yes no\nyes:\n  set answer 1\n  return ok\nno:\n  set answer 0\n  return ok\nend')
    (pkg/'client.vive').write_text('proc accept in input:bytes answer?:word ok = answer err =\n'
        '  call text.valid input answer ?\n  return ok\nend')
    cases=[(b'',1),('Aé'.encode(),1),(b'\xc3(',0),(b'a'*31+b'\xf0\x9f\xa6\x86',1),
           (b'a'*31+b'\xf0\x9f\xa6',0)]
    cache=tmp/'utf8-cache'
    for arm in ('surface','core'):
        cores=['scan.vive','client.vive']
        if arm=='core':
            cores.append('policy-core.vive')
        (pkg/'vive.toml').write_text('[package]\nname="utf8"\nversion="1"\nsources=["std/utf8.vive"]\n'
            +module('text',interface='api.vive',core=cores,surface=['policy.vive'] if arm=='surface' else [])
            +'[exports]\n"text.accept"="vive_accept_utf8"\n')
        out=pkg/(arm+'.so')
        command('build',pkg,cache,'-o',out)
        accept=ctypes.CDLL(str(out)).vive_accept_utf8
        accept.argtypes=[ctypes.c_void_p,ctypes.c_size_t,ctypes.POINTER(WORD)]
        accept.restype=ctypes.c_bool
        for data,expected in cases:
            result=WORD(99)
            assert accept(data,len(data),ctypes.byref(result)) and result.value==expected
            obs=command('run',pkg,cache,'--entry','text.accept','--inputs','hex:'+data.hex())
            assert obs==dict(status='ok',result=expected),obs
    print('UTF-8 stdlib validator: both policy languages return the expected answer on five inputs.')


def owned_provider_package(tmp):
    """Move a public owned result from a Core provider through an object-only package."""
    fixtures=ROOT/'surface/tests/collections/opaque'
    vector,bag,client=(tmp/n for n in ('provider-vector','bag','bag-client'))
    copy_core_sources(ROOT/'core/std/owned_vector.vive',vector/'owned_vector.vive')
    (vector/'vive.toml').write_text('[package]\nname="vector"\nversion="1"\nsources=["owned_vector.vive"]\n')
    bag.mkdir(); client.mkdir()
    shutil.copy(fixtures/'peer/fixture/bag.vive',bag/'bag.vive')
    shutil.copy(fixtures/'application.vive',client/'application.vive')
    (bag/'vive.toml').write_text('[package]\nname="defs"\nversion="1"\n[dependencies]\nvector={path="../provider-vector"}\n'
        +module('bag',surface=['bag.vive']))
    cache=tmp/'bag-cache'
    command('pack',bag,cache,'-o',tmp/'bag.vpkg')
    (client/'vive.toml').write_text('[package]\nname="app"\nversion="1"\n[dependencies]\ndefs={artifact="../bag.vpkg"}\n'
        +module('application',surface=['application.vive'])+'[exports]\n"application.run"="vive_run"\n')
    out=client/'bag.so'; command('build',client,cache,'-o',out)
    run=ctypes.CDLL(str(out)).vive_run
    run.restype=ctypes.c_bool
    run.argtypes=[WORD]*4+[ctypes.POINTER(WORD)]*4
    words=[WORD(99) for _ in range(4)]
    assert run(3,1,3,0,*map(ctypes.byref,words)) and [x.value for x in words]==[0,6,3,3]
    words=[WORD(99) for _ in range(4)]
    assert not run(1,4,2,1,*map(ctypes.byref,words)) and [x.value for x in words]==[99]*4
    src=client/'application.vive'
    src.write_text(src.read_text().replace('v.release(numbers)','v.discard(numbers)'))
    command('check',client,cache,error="'bag.discard' is private")
    print('Object-only providers share owners and preserve private finalization on a normal exit and a trap.')


def borrowed_deque_package(tmp):
    """Keep the issuer and the helper in separate, independently packed libraries."""
    queue, pair, app = (tmp / n for n in ("deqs", "pair", "borrowed"))
    cache = tmp / "deque-cache"
    for pkg in (queue, pair, app):
        pkg.mkdir()

    def base(p):
        return f'[package]\nname="{p.name}"\nversion="1"\n'

    shutil.copy(ROOT / "surface/std/deque.vive", queue / "deque.vive")
    (queue / "vive.toml").write_text(base(queue) + module("std.deque", surface=["deque.vive"])
        + '[dependencies]\nstd={modules=["deque_into_iter"]}\n')
    (pair / "vive.toml").write_text(base(pair) + module("pair", interface="api.vive",
        core=["call.vive"], surface=["body.vive"])
        + '[dependencies]\ndeqs={path="../deqs"}\n')
    header = "module pair; import std.deque as d;\n"
    contract = "(view left:d.Deque,view right:d.Deque,edit pos:d.Iter@left)->d.Value;"
    (pair / "api.vive").write_text(header + "pub step" + contract + "pub via" + contract)
    (pair / "call.vive").write_text("""implements via in q spare cursor result?
  call step q spare cursor result ?
  return ok
end
""")
    (pair / "body.vive").write_text(header + """
pub item = d.iter_next();
implements step(parent,spare,cursor) {
  match item(parent,cursor) { Ok(value) => { return value; } Err(_) => { return 100; } }
}
""")
    api = pair / "api.vive"
    original = api.read_text()
    api.write_text(original.replace("@left", "@parent", 1))
    command("check", pair, cache, error="unknown parent 'parent' in shared signature")
    api.write_text(original.replace("@left", "@right", 1))
    implementation = pair / "body.vive"
    body = implementation.read_text()
    typed = "step(view parent:d.Deque,view spare:d.Deque,edit cursor:d.Iter@parent)->d.Value"
    implementation.write_text(body.replace("implements step(parent,spare,cursor)", typed))
    command("check", pair, cache, error="shared parent")
    implementation.write_text(body)
    api.write_text(original)
    src = (ROOT / "surface/tests/modules/composition/deque_helpers.vive").read_text()
    src = src.replace("import std.deque as d;", "import std.deque as d; import pair as p; pub advance = p.via();")
    src = src.replace("step(a,q) + step(b,q)", "advance(q,other,a) + p.step(q,other,b)")
    client = app / "client.vive"
    manifest = base(app) + module("borrowed", surface=["client.vive"]) + '[exports]\n"borrowed.run"="vive_run"\n[dependencies]\n'
    client.write_text(src)
    # One package places the private scratch Result outside the issuer's
    # file and resolves the Core implementation after the issuer is checked.
    together = tmp / "together.toml"
    together.write_text('[package]\nname="together"\nversion="1"\n[dependencies]\nstd={modules=["deque_into_iter"]}\n'
        + module("std.deque", surface=["deqs/deque.vive"])
        + module("pair", interface="pair/api.vive", core=["pair/call.vive"], surface=["pair/body.vive"])
        + module("borrowed", surface=["borrowed/client.vive"]))
    assert command("run", together, cache, "--entry", "borrowed.run", "--inputs", "1") == dict(status="ok", result=124)
    cases = [(1, 124), (5, 0), (2**64-1, None)]
    for mode in ("source", "bodies", "objects"):
        if mode == "bodies":
            for pkg in (queue, pair):
                for kind, flags in (("bodies", ["--body", "*"]), ("objects", ["--no-summaries"])):
                    command("pack", pkg, cache, *flags, "-o", tmp / f"{pkg.name}-{kind}.vpkg")
            shutil.rmtree(queue)
            shutil.rmtree(pair)
        deps = [f'{n}={{path="../{n}"}}' if mode == "source" else
                f'{n}={{artifact="../{n}-{mode}.vpkg"}}' for n in ("deqs", "pair")]
        (app / "vive.toml").write_text(manifest + "\n".join(deps))
        work = cache if mode == "source" else tmp / f"deque-{mode}"
        out = app / f"{mode}.so"
        command("build", app, work, "-o", out)
        run = ctypes.CDLL(str(out)).vive_run
        run.argtypes = [WORD, ctypes.POINTER(WORD)]
        run.restype = ctypes.c_bool
        for x, expected in cases:
            if mode != "objects":
                ref = command("run", app, work, "--entry", "borrowed.run", "--inputs", str(x))
                assert ref == dict(status="err" if expected is None else "ok", result=expected), ref
            n = WORD(77)
            actual = (run(x, ctypes.byref(n)), n.value)
            assert actual == ((False, 77) if expected is None else (True, expected)), (mode, x, actual)
        client.write_text(src.replace("p.step(q,other,b)", "p.step(other,q,b)"))
        command("check", app, work, error="iterator argument belongs to a different parent")
        client.write_text(src)
    print("Source and archived deque helpers retain both cursors and reject a substituted parent.")


def history(tmp):
    fixture=ROOT/'surface/tests/algorithms/one-head-history'
    vector=tmp/'vector'
    copy_core_sources(ROOT/'core/std/owned_vector.vive',vector/'owned_vector.vive')
    (vector/'vive.toml').write_text('[package]\nname="vector"\nversion="1"\nsources=["owned_vector.vive"]\n')
    p=tmp/'history';p.mkdir()
    shutil.copy(fixture/'source.vive',p/'source.vive')
    name='defra.one_head_history'
    (p/'vive.toml').write_text('[package]\nname="history"\nversion="1"\n[dependencies]\nvector={path="../vector"}\n'+
        module(name,surface=['source.vive'])+f'[exports]\n"{name}.run"="vive_walk"\n')
    out=p/'walk.so';cache=tmp/'walk-cache'
    command('build',p,cache,'-o',out)
    fn=ctypes.CDLL(str(out)).vive_walk
    with (fixture/'histories.tsv').open() as source:
        for r in csv.DictReader(source,delimiter='\t'):
            inputs=[int(r[k]) for k in ('parents','availability','root','depth','fuel')]
            words=[int(r['tag']),int(r['value'])]
            observe(p,cache,fn,name+'.run',inputs,words,words)
    print('One-head history: 14 original histories through the package Reference and native worker.')


if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='vive-mixed-oracle-') as directory:
        for run in (independent,effects,places,shared_nominal,task_exits,word_window,utf8,owned_provider_package,borrowed_deque_package,history):
            run(Path(directory))
