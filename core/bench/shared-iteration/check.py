"""Compare anchored iterators with Rust collections and the checked interpreter."""
import argparse
import itertools
import os
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MASK = 2**64 - 1
SENTINEL = MASK - 1
SEQUENCES = ('deque', 'list')
FAMILIES = (*SEQUENCES, 'map', 'set')


def run(argv, **kwargs):
    return subprocess.run(argv, check=True, text=True, **kwargs)


def workload(name, tmp):
    if name != 'list':
        return HERE/(name+'.vive')
    # Exercise the same endpoint, second-reader, fault and reuse history on both sequences.
    source = (HERE/'deque.vive').read_text().replace('std.owned_deque', 'std.linked_list')
    source = source.replace('"rows.vive"', f'"{os.path.relpath(HERE/"rows.vive", tmp)}"')
    source = source.replace('DequeIter','ListIter').replace('Deque','LinkedList').replace('deque_','list_')
    path = tmp/'list.vive'
    path.write_text(source)
    return path


def build(name, native, tmp, trace, sanitize):
    unit = tmp / 'unit.c'
    unit.write_bytes(subprocess.check_output([native, 'export', workload(name,tmp),
                                             name + '_history', 'vive_walk']))
    flags = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all',
             '-fno-omit-frame-pointer'] if sanitize else []
    if trace:
        flags.append('-DTRACE')
    exe = tmp / (name + ('-trace' if trace else '-normal'))
    run([os.getenv('CC', 'cc'), '-O2', '-std=c11', *flags, '-I', CORE/'runtime',
         '-I', tmp, HERE/'host.c', '-o', exe])
    return exe


def lines(exe, args):
    rows = [' '.join(map(str, case)) for case in args]
    return run(exe, input='\n'.join(rows)+'\n', capture_output=True).stdout.splitlines()


def functional(name, exe, rust, tmp):
    cases = []
    for n in (0, 1, 3, 4, 5, 9, 17, 33, 65, 127):
        for reserve in sorted({0, n, 4*n}):
            edits = (0,1,n//2,n+2) if name in SEQUENCES else (0,1)
            masks = (0,MASK,0xaaaaaaaaaaaaaaaa,0x7149) if name in SEQUENCES else (0,)
            for edit, mask, limit in itertools.product(sorted(set(edits)), masks, sorted({0,1,n//2,n,n+3})):
                cases.append((n,reserve,edit,mask,limit,0))
    native = lines([exe], [(*c,-1) for c in cases])
    oracle = lines([rust,name], cases)
    full = {}
    records = []
    frames = []
    for c, got, control in zip(cases,native,oracle,strict=True):
        n,reserve,edit,mask,limit,_=c
        ok, rows, left, held, *raw = map(int,got.split())
        assert ok and len(raw)==3*rows, (c,got)
        visits = [tuple(raw[i:i+3]) for i in range(0,len(raw),3)]
        want = list(map(int,control.split()))
        if name in SEQUENCES:
            assert raw==want and rows==min(n,limit) and left==n-rows, (c,got,want)
            assert held==(edit%n if n else MASK), (c,held)
        else:
            resident = list(zip(want[::2],want[1::2],strict=True))
            assert rows==min(len(resident),limit) and left==len(resident)-rows, (c,got)
            assert [r[2] for r in visits]==list(range(len(resident)-1,left-1,-1)), (c,got)
            key=(n,reserve,edit)
            if rows==len(resident):
                assert sorted((k,g) for k,g,_ in visits)==resident, (c,got,resident)
                full[key]=visits
            records.append((key,visits,held))
        if n<=33:
            frames.append((*c,rows,left,held,','.join(map(str,raw)) or '-'))
    if name not in SEQUENCES:
        for key,visits,held in records:
            whole=full[key]
            assert visits==whole[:len(visits)] and held==(whole[0][0] if whole else MASK), (key,visits,held)
    samples=random.Random(76).sample(frames,min(48,len(frames)))
    samples.extend(next(row for row in frames if row[0]==size and row[4]==size+3)
                   for size in (0,1,3,4,5,9,17,33))
    frames=list(dict.fromkeys(samples))
    ref_source=tmp/(name+'.cases')
    ref_source.write_text(''.join(' '.join(map(str,row))+'\n' for row in frames))
    return len(cases),len(frames),ref_source


def custody(name, exe):
    count=0
    for n,reserve,edit in itertools.product((0,1,5,12,20),(0,16),(0,1)):
        base=(n,reserve,edit,0xaaaa,n+1)
        def observe(mode,denials):
            return lines([exe],[(*base,mode,d) for d in denials])
        taken=observe(1,[-1])[0].split(' | ')[1].split()
        attempts=int(taken[2])
        denies=[-1,*range(attempts+1)]
        regular=observe(0,denies)
        setup=observe(1,denies)
        fault=observe(2,denies)
        for deny,walk,build,abort in zip(denies,regular,setup,fault,strict=True):
            status,trace=walk.split(' | ')
            base_state,base_trace=build.split(' | ')
            crash,crash_trace=abort.split(' | ')
            assert trace==base_trace, (name,base,deny,trace,base_trace)
            # All three paths release the same original payloads exactly once.
            assert trace.split()[2:]==crash_trace.split()[2:], (name,base,deny,trace,crash_trace)
            assert status.split()[0]==base_state.split()[0], (name,base,deny)
            assert int(crash.split()[0])==(int(status.split()[0]) and n==0), (name,base,deny,crash)
            if int(status.split()[0])==0:
                assert list(map(int,status.split()[1:]))==[SENTINEL]*3
            count+=1
    return count


def rejections(native,tmp):
    count=0
    for name,typ,params,iterator,outputs in (
        ('deque','Deque<word>','word','DequeIter<word>','item'),
        ('list','LinkedList<word>','word','ListIter<word>','item'),
        ('map','HashMap<word,word>','word,word','HashMapIter<word,word>','item extra'),
        ('set','HashSet<word>','word','HashSetIter<word>','item')):
        module = dict(deque='owned_deque', list='linked_list', map='owned_hash_map', set='owned_hash_set')[name]
        symbols = [typ.split('<')[0], iterator.split('<')[0], name+'_iter', name+'_iter_next']
        if name == 'map':
            symbols.extend(['HashMapProjection', 'MapOnlyKeys', 'MapOnlyValues',
                            'map_keys', 'map_keys_next', 'map_values_next'])
        prefix = f"import std.{module} ({', '.join(symbols)})\n"
        def check(label,body,reason):
            path=tmp/(label+'.vive')
            path.write_text(prefix+body)
            err=subprocess.run([native,'export',path,'bad','vive_bad'],capture_output=True,text=True)
            assert err.returncode and reason in err.stderr,(name,label,err.stderr)
        locals_=f'  locals a:ref<{typ}> b:ref<{typ}> it:{iterator}@a item:ref<word> extra:ref<word>\n'
        sig=f'pub proc bad(one:{typ}, two:{typ}) ok = err =\n'+locals_
        opened=f'  ref.local a one\n  ref.local b two\n  call {name}_iter<{params}> a it else fail\n'
        check('wrong-root',sig+opened+f'  call {name}_iter_next<{params}> b it {outputs} else fail\n  fault\nfail:\n  fault\nend\n','different view')
        check('live-item',sig.replace(') ok = err =', ', seen?:word) ok = seen err =')+opened+f'  call {name}_iter_next<{params}> a it {outputs} else empty\n  drop it\n  drop a\n  drop one\n  ref.word seen item\n  return ok\nempty:\n  fault\nfail:\n  fault\nend\n','live read span or reference')
        count+=2
        if name == 'map':
            keys = 'HashMapProjection<word,word,MapOnlyKeys>'
            root = 'ref<HashMap<word,word>>'
            check('projection-root', f'pub proc bad(a:{root}, b:{root}, it:{keys}@a, k?:ref<word>@b) ok = k err =\n'
                  '  call map_keys_next<word,word> b it k ?\n  return ok\nend\n', 'different view')
            check('projection-kind', f'pub proc bad(a:{root}, it:{keys}@a, v?:ref<word>@a) ok = v err =\n'
                  '  call map_values_next<word,word> a it v ?\n  return ok\nend\n', 'MapOnlyValues')
            check('projection-loan', f'pub proc bad(one:{typ}, seen?:word) ok = seen err =\n'
                  f'  locals a:{root} it:{keys}@a item:ref<word>\n'
                  '  ref.local a one\n  call map_keys<word,word> a it else missing\n  call map_keys_next<word,word> a it item else empty\n'
                  '  drop it\n  drop a\n  drop one\n  ref.word seen item\n  return ok\nmissing:\n  fault\nempty:\n  fault\nend\n', 'live read span or reference')
            count+=3
    return count


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    p.add_argument('--native',type=Path,default=CORE/'.lake/build/bin/nativeC')
    p.add_argument('--lean-core',type=Path,default=CORE)
    a=p.parse_args()
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        rust=tmp/'oracle'
        run([os.getenv('RUSTC','rustc'),'--edition=2021','-O',HERE/'oracle.rs','-o',rust])
        for name in FAMILIES:
            n,frames,inputs=functional(name,build(name,a.native,tmp,False,a.sanitize),rust,tmp)
            result=run(['lake','env','lean','--run',HERE/'Reference.lean',workload(name,tmp),
                        name+'_history',inputs],cwd=a.lean_core,capture_output=True)
            trace=custody(name,build(name,a.native,tmp,True,a.sanitize))
            print(f'{name}: {n} ordered/physical traces, {trace} allocation, fault and drop histories; {result.stdout.strip()}',flush=True)
        print(f'{rejections(a.native,tmp)} cross-root or live-item uses rejected',flush=True)


if __name__=='__main__':
    main()
