"""Check original allocations, the untouched sibling and comparator refusal for both directions."""
import argparse,itertools,json,os
from pathlib import Path
from check_words import HERE,CORE,run


def resident_rank(n, shape, tag):
    i=tag-1
    return (i,n-i,(i*11939+17)%23,1,min(i,n-i))[shape]


def reference_fixture(src, out):
    lines=[]
    for line in src.read_text().splitlines():
        if line.startswith('import '):line='import '+os.path.relpath(HERE/line[7:],out)
        elif line.startswith('private foreign trusted nounwind proc phase '):line='private proc phase in point:word ok = err =\n  return ok\nend'
        lines.append(line)
    plain=out/'reference.vive'
    plain.write_text('\n'.join(lines)+'\n')
    return plain


def qualify(issuer,out,stable=False):
    out.mkdir();src=HERE/'owners.vive';bind=issuer/'.lake/build/bin';cc=os.environ['CC'];rust=os.environ['RUSTC']
    version=run([rust,'--version']).strip();assert version.startswith('rustc 1.88.0 ')
    entry='stable_residents' if stable else 'sort_residents'
    (out/'unit.c').write_text(run([bind/'nativeC','export',src,entry,'vive_owned_sort','--trust-foreign-module',src]));binaries=[]
    for name,opts in [('release',['-O3','-march=x86-64-v3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        mode=['-DSTABLE'] if stable else []
        exe=out/name;run([cc,'-std=c11',*opts,*mode,'-I',out,'-I',issuer/'runtime',HERE/'owner_host.c','-o',exe]);binaries.append(exe)
    stock=out/'stock';run([rust,'--edition=2021','-Copt-level=3',HERE/'owner_stock.rs','-o',stock]);cases=[]
    for n in (0,1,2,7,15,16,17,33,64,127):
        cuts=sorted({0,1,n//2,n,n+1});target=sorted({0,1,n//2+1,n,n+1})
        cases.extend((n,*row) for row in itertools.product(cuts,(0,1),range(5 if stable else 4),(0,1),target))
    tape=''.join(' '.join(map(str,r))+'\n' for r in cases);(out/'cases.tsv').write_text(tape)
    gold=run([stock,'stable'] if stable else [stock],tape);(out/'rust.tsv').write_text(gold)
    current=[run([exe],tape) for exe in binaries];assert current[0]==current[1];(out/'native.tsv').write_text(current[0]);refs=[]
    stats=dict(histories=len(cases),sorted=0,refused=0,invalid_cut=0,changed_on_refusal=0,original_owner_observations=0,allocations_during_sort=0)
    for case,left,right in zip(cases,current[0].splitlines(),gold.splitlines(),strict=True):
        n,cut,half,shape,rev,block=case;h,delta,*events=left.split();h=int(h);allocations=int(delta)
        assert 0 <= allocations <= (2 if stable else 0)
        stats['allocations_during_sort'] += allocations
        original=list(range(1,n+1));pairs=[tuple(map(int,e.split(':'))) for e in events];assert len({i for i,_ in pairs})==n
        actual=[tag for _,tag in pairs][::-1];ok,*stock_values=map(int,right.split());assert sorted(actual)==original and sorted(stock_values)==original
        def rank(tag):
            return resident_rank(n,shape,tag)
        seed=7+ok
        for tag in reversed(actual):seed=(seed*33+tag)&((1<<64)-1)
        assert seed==h,(case,ok,actual,h)
        start,stop=(0,cut) if half==0 else (cut,n)
        if cut>n:
            assert not ok and actual==stock_values==original;stats['invalid_cut']+=1
        else:
            for vals in (actual,stock_values):
                assert vals[:start]==original[:start] and vals[stop:]==original[stop:]
                if ok:
                    ranks=list(map(rank,vals[start:stop]));assert ranks==sorted(ranks,reverse=bool(rev))
            if ok:stats['sorted']+=1
            else:
                assert 1<=block<=n and block in original[start:stop] and stop-start>=2
                stats['refused']+=1;stats['changed_on_refusal']+=actual!=original
            if stable:
                if ok:
                    assert actual == stock_values, case
                # At every ordinary exit equal residents still have their
                # original encounter order, including after a refused merge.
                groups={}
                for tag in actual[start:stop]: groups.setdefault(rank(tag),[]).append(tag)
                assert all(tags == sorted(tags) for tags in groups.values()), case
        stats['original_owner_observations']+=n
        if n in (0,2,7,17) and cut in {n//2,n+1} and shape in (0,2) and block in (0,n//2+1):refs.append((entry,*case,1,h))
    assert stats['changed_on_refusal']>0
    if stable:
        # Refuse each of the two real scratch allocations. The original
        # native allocator follows each resident through the in-place fallback.
        picked=[(case,gold_line) for case,gold_line,ordinary in zip(cases,gold.splitlines(),current[0].splitlines(),strict=True)
                if case[0] in (33,127) and case[3] in (2,4) and case[1] in (case[0]//2,case[0])
                and int(ordinary.split()[1])==2]
        denied_refs=[]
        stats['denied_scratch']=0
        stats['fallback_comparator_refusals']=0
        stats['fallback_original_owner_observations']=0
        stats['denied_two_run_sorts']=0
        input_tape=''.join(' '.join(map(str,case))+'\n' for case,_ in picked)
        for denial in (0,1):
            images=[run([exe,str(denial)],input_tape) for exe in binaries]
            assert images[0]==images[1]
            (out/f'fallback-{denial}.tsv').write_text(images[0])
            for (case,stock_line),image in zip(picked,images[0].splitlines(),strict=True):
                n,cut,half,shape,rev,block=case
                ok,*expected=map(int,stock_line.split())
                h,attempts,denied_at,*drops=image.split()
                ids=[int(event.split(':')[1]) for event in reversed(drops)]
                seed=7+ok
                for tag in reversed(ids): seed=(seed*33+tag) % (1<<64)
                assert int(h)==seed and int(attempts)==denial+1 and sorted(ids)==list(range(1,n+1))
                first,last=(0,cut) if half==0 else (cut,n)
                assert ids[:first]==list(range(1,first+1)) and ids[last:]==list(range(last+1,n+1))
                if ok: assert ids==expected
                else:
                    by_key={}
                    for tag in ids[first:last]: by_key.setdefault(resident_rank(n,shape,tag),[]).append(tag)
                    assert all(group==sorted(group) for group in by_key.values())
                stats['denied_scratch']+=1
                stats['denied_two_run_sorts']+=shape==4 and not rev and ok
                stats['fallback_comparator_refusals']+=not ok
                stats['fallback_original_owner_observations']+=n
                if n==33 and cut==n and half==0 and block in (0,n//2+1,n):
                    denied_refs.append((entry,*case,denied_at,1,h))
        assert stats['denied_two_run_sorts'] and stats['fallback_comparator_refusals']
    plain=reference_fixture(src,out);t=out/'reference.tsv';t.write_text(''.join(' '.join(map(str,row))+'\n' for row in refs));stats['reference']=run(['lean','--run',HERE/'Reference.lean',plain,t]).strip()
    if stable:
        tape=out/'reference-fallback.tsv'
        tape.write_text(''.join(' '.join(map(str,row))+'\n' for row in denied_refs))
        stats['fallback_reference']=run(['lean','--run',HERE/'Reference.lean',plain,tape,'deny']).strip()
    stats.update(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),rust=version,stable=stable);(out/'qualification.json').write_text(json.dumps(stats,indent=2)+'\n');print(stats,flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--issuer',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);ap.add_argument('--stable',action='store_true');args=ap.parse_args();qualify(args.issuer,args.out,args.stable)
