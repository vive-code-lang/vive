"""Check shared tree lookups after releasing the equal query and while reading the resident key."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BINS=CORE/'.lake/build/bin'
MASK=2**64-1


def expected(is_map,n,target,denied):
    calls=0
    events=[]
    residents=[]
    h=7
    def alloc():
        nonlocal calls
        i=calls
        calls+=1
        return None if denied==i else i
    def fold(*values):
        nonlocal h
        for v in values:
            h=(h*33+v)&MASK
    def finish(ok):
        for key,rank,payload,id_ in reversed(residents):
            if is_map:
                events.append((payload,16,id_))
                fold(rank,id_,id_^90)
            events.append((key,8,rank))
        return int(ok),h if ok else 0,calls,events
    for _ in range(3):
        if alloc() is None:
            return finish(False)
    for i in range(n):
        key=alloc()
        if key is None:
            return finish(False)
        val=alloc() if is_map else None
        if is_map and val is None:
            events.append((key,8,2*i))
            return finish(False)
        residents.append((key,2*i,val,10+i))
    query=alloc()
    if query is None:
        return finish(False)
    events.append((query,8,target))
    hit=next((x for x in residents if x[1]==target),None)
    if is_map:
        if hit:
            _,rank,_,id_=hit
            fold(rank,id_,id_^90,id_,id_^90)
        else:
            fold(31)
    else:
        h=hit[1] if hit else 31
    return finish(True)


def negatives(tmp):
    programs={
        'tree_view': ('proc bad in tree:BTreeMap<word,word> q:word ok = err =\n'
                      '  locals src:ref<BTreeMap<word,word>> key:ref<word> pair:ref<KeyValue<word,word>>\n'
                      '  ref.local src tree\n  ref.local key q\n  call btree_get_key_value<word,word> src key pair else miss\n'
                      '  drop key\n  drop src\n  fault\nmiss:\n  fault\nend','live read span or reference'),
        'slots_origin': ('proc bad in a:ref<slots<word>> b:ref<slots<word>> out?:ref<word>@a ok a b out err a b\n'
                         '  slots.borrow out b 0 else miss\n  return ok\nmiss:\n  return err\nend','must derive from'),
        'slots_edit': ('proc bad in store:slots<word> value:word ok = err =\n'
                       '  locals view:ref<slots<word>> held:ref<word>\n  ref.local view store\n'
                       '  slots.borrow held view 0 else miss\n  slots.put store 0 value else bad\n'
                       '  fault\nbad:\n  fault\nmiss:\n  fault\nend','live read span or reference'),
    }
    for name,(body,reason) in programs.items():
        p=tmp/f'{name}.vive'
        p.write_text(f'import storage\nimport {os.path.relpath(CORE/"std/btree.vive",tmp)}\n'+body+'\n')
        check=subprocess.run([BINS/'vive','check',p],text=True,capture_output=True)
        assert check.returncode==1 and reason in check.stderr,(name,check.stderr)
    return len(programs)


def main(sanitize):
    total=references=0
    with tempfile.TemporaryDirectory() as folder:
        tmp=Path(folder).resolve()
        for name,filename,is_map in [('lookup_custody','custody.vive',True),('set_lookup','set_lookup.vive',False)]:
            src=HERE/filename
            (tmp/'unit.c').write_bytes(subprocess.check_output([BINS/'nativeC','export',src,name,'vive_lookup']))
            flags=['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
            exe=tmp/'probe'
            subprocess.run([os.environ.get('CC','cc'),'-O2','-std=c11',*flags,'-I',CORE/'runtime',
                            '-I',tmp,HERE/'lookup_audit.c','-o',exe],check=True)
            runs=[(n,q,d) for n in (0,1,4,9,11)
                  for q,d in product((*range(2*n+2),MASK),(-1,*range(3+(2 if is_map else 1)*n+2)))]
            raw=''.join(f'{n} {q} {d}\n' for n,q,d in runs)
            rows=subprocess.check_output([exe],input=raw,text=True).splitlines()
            for j,(args,row) in enumerate(zip(runs,rows,strict=True)):
                ok,h,calls,events=expected(is_map,*args)
                first,digest,num,*tokens=row.split()
                trace=[tuple(map(int,v.split(','))) for v in tokens]
                assert (int(first),int(digest),int(num),trace)==(ok,h,calls,events),(name,args,row,events)
                if j%69==0 or (args[0]==9 and args[1] in (0,5,8) and args[2]==-1):
                    deny=['--deny-allocation',str(args[2])] if args[2]>=0 else []
                    v=json.loads(subprocess.check_output([BINS/'nativeC','reference',src,name,*map(str,args[:2]),*deny]))
                    assert v=={'status':'ok' if ok else 'err','result':h if ok else None},(name,args,v)
                    references+=1
            total+=len(runs)
        refusals=negatives(tmp)
    print(f'{total} map/set query-release, resident alias and denial histories, {references} reference cases '
          f'and {refusals} loan refusals passed')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    main(parser.parse_args().sanitize)
