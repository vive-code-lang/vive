"""Check the independent receiver against the original input and result table."""
import ctypes
import json
import shutil

from check import ROOT, invoke, run
from mixed_oracle import ORACLE, module, observe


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
    main='[package]\nlanguage="1"\nname="receiver"\nversion="1"\n'
    modules=(module('p',interface='p.vive')+module('q',interface='q.vive')+
             module('casts',surface=['cast.vive'])+module('probe',interface='api.vive',core=['poke.vive'],surface=['policy.vive']))
    (p/'vive.toml').write_text(main+modules+'[exports]\n'+''.join(f'"{qualify(n)}"="vive_{n}"\n' for n in sorted(entries)))
    cache=tmp/'receiver-cache'
    out=p/'oracle.so'
    invoke(p, cache, 'build', '-o', out)
    lib=ctypes.CDLL(str(out))
    for row in doc['runtime_cases']:
        name=row['entry']; e=row['expected']
        observe(p,cache,getattr(lib,'vive_'+name),qualify(name),list(map(int,row['semantic_inputs'])),
                e['words'] if e['Core_ok'] else None,e['pointer_words'])
    policy=p/'policy.vive'
    body=policy.read_text()
    mutation=doc['static_obligations'][0]['variant']
    policy.write_text(body.replace(mutation['old'],mutation['new']))
    invoke(p, cache, 'check', error='can trap')
    policy.write_text(body)
    (p/'cast.vive').write_text(cast.replace('q.Small(x)','x'))
    invoke(p, cache, 'check', error='incompatible contracts')
    (p/'cast.vive').write_text(cast)
    policy.write_text(body+'\nhidden(x:N)->N { return x; }\n')
    (p/'cast.vive').write_text('module casts; import probe; pub nominal_cast(x:probe.N)->probe.N { return probe.hidden(x); }')
    line = len(policy.read_text().splitlines())
    invoke(p, cache, 'check', error=f"'probe.hidden' is private to its module (declared at policy.vive:{line}:1)")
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
        invoke(p, cache, 'check', error=message)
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
    invoke(p, cache, 'check', error='closed Source')
    print('Independent receiver: 12 Reference and 12 native pointer results, seven static obligations.')


if __name__ == "__main__":
    run(independent)
