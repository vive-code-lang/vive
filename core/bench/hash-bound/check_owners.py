"""Follow original resident, duplicate, query, and builder allocations through a bound hash map."""
import argparse,itertools,json,os,subprocess
from pathlib import Path
from check import CORE,HERE,run


def qualify(out,issuer,collection):
    out.mkdir();src=HERE/'owners.vive';tools=issuer/'.lake/build/bin';rust=os.environ['RUSTC'];ver=run([rust,'--version']).strip();assert ver.startswith('rustc 1.88.0 ')
    stock=out/'stock';run([rust,'--edition=2021','-Copt-level=3',HERE/'owned_stock.rs','-o',stock]);stats=dict(normal=0,denials=0,residents=0,queries=0,physical_offers_returned=0,duplicate_offers_returned=0,refusing_offers_returned=0)
    is_set=collection=='set'
    reference=[]
    for algorithm,prefix in enumerate(('rotated','collision','refusing')):
        entry=prefix+('_set_owners' if is_set else '_owners')
        work=out/entry;work.mkdir();(work/'owner_unit.c').write_text(run([tools/'nativeC','export',src,entry,'vive_owners','--trust-foreign-module',src]));binaries=[]
        for flavor,opts in [('release',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
            exe=work/flavor;run([os.environ['CC'],*opts,'-std=c11','-I',work,'-I',issuer/'runtime',HERE/'owner_host.c','-o',exe]);binaries.append(exe)
        def observe(cases):
            tape=''.join(' '.join(map(str,x))+'\n' for x in cases);images=[run([p],tape) for p in binaries];assert images[0]==images[1];return [l.split() for l in images[0].splitlines()]
        modes = (0, 1, 2) if algorithm != 2 else (0, 1)
        cases=list(itertools.product((17,23,2**64-1),modes));normals=observe([(*c,-1) for c in cases]);denied=[];base={};histories=[]
        for (seed,mode),row in zip(cases,normals,strict=True):
            opened,start,attempts,h=map(int,row[:4]);expected=int(mode!=1 and algorithm!=2);assert opened==expected
            assert expected or attempts==0;base[seed,mode]=row;denied.extend((seed,mode,i) for i in range(attempts));histories.append((seed,mode,-1,row));stats['normal']+=1
        if algorithm != 2:
            assert denied, "the owning histories should exercise a physical grow refusal"
        for case,row in zip(denied,observe(denied),strict=True):
            assert int(row[0])==0 and int(row[2])==case[2]+1;histories.append((*case,row));stats['denials']+=1
        oracle=''.join(f'{algorithm+3*is_set} {seed} {mode} {row[0]}\n' for seed,mode,_,row in histories)
        answers=list(map(int,run([stock],oracle).splitlines()))
        for (seed,mode,denied_at,row),gold in zip(histories,answers,strict=True):
            opened,start,attempts,h=map(int,row[:4]);assert h==gold
            reference.append((entry,seed,mode,1_000_000 if denied_at<0 else start+denied_at,h))
            events=sorted(tuple(map(int,e.split(':'))) for e in row[4:]);assert len({e[0] for e in events})==len(events)
            residents = 16 if mode == 2 else 6
            # Original pairs retain their exact IDs on both arms; only
            # independent query allocations are freed during lookup (phase 5).
            before=sorted(tuple(map(int,e.split(':'))) for e in base[seed,mode][4:])
            offered_count=1 if is_set else 2
            originals=[e for e in events if e[0]<start-offered_count];gold_orig=[e for e in before if e[0]<start-offered_count];assert originals==gold_orig
            assert len(originals)==(residents if is_set else 2*residents) and all(e[2]==(6 if is_set and e[1]==3 else 4) for e in originals)
            offers=[e for e in events if start-offered_count<=e[0]<start];released=4 if opened else (1 if is_set and mode==1 else 3)
            assert len(offers)==offered_count and all(e[2]==released for e in offers)
            queries=[e for e in events if e[0]>=start];assert len(queries)==residents+opened+int(is_set) and all(e[2]==5 for e in queries)
            stats['residents']+=len(originals);stats['queries']+=len(queries)
            stats['physical_offers_returned']+=int(denied_at>=0);stats['duplicate_offers_returned']+=int(mode==1 and not is_set);stats['refusing_offers_returned']+=int(mode==0 and algorithm==2)
        (work/'observations.json').write_text(json.dumps(histories,indent=2)+'\n');(work/'rust.tsv').write_text('\n'.join(map(str,answers))+'\n')
    reference_program=[]
    for line in src.read_text().splitlines():
        if line.startswith('import '):line='import '+os.path.relpath(HERE/line[7:],out)
        elif line.startswith('private foreign trusted nounwind proc observe '):
            line='private proc observe in phase:word opened:word ok = err =\n  return ok\nend'
        reference_program.append(line)
    ref=out/'reference.vive';ref.write_text('\n'.join(reference_program)+'\n')
    tape=out/'reference.tsv';tape.write_text(''.join(' '.join(map(str,row))+'\n' for row in reference))
    stats['reference']=run(['lean','--run',HERE/'Reference.lean',ref,tape,'deny']).strip()
    bad=HERE/'rejected/query-lifetime.vive'
    negative=subprocess.run([tools/'vive','check',bad],text=True,capture_output=True)
    (out/'query-lifetime.stderr').write_text(negative.stderr)
    assert negative.returncode and "reference result 'value' must derive from 'query'" in negative.stderr,negative.stderr
    stats.update(collection=collection,source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),rust=ver)
    (out/'qualification.json').write_text(json.dumps(stats,indent=2)+'\n');print(json.dumps(stats),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--issuer',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--collection',choices=['map','set'],default='map')
    a=p.parse_args();qualify(a.out,a.issuer,a.collection)
