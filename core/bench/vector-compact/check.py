"""Exercise early finish, insertion into gaps, live-loan exclusion and unwind."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BINS = CORE/'.lake/build/bin'
SOURCE = HERE/'trace.vive'
MASK = 2**64 - 1


def expected(pending, n, keep, steps, mode, denied):
    calls = 0
    events = []
    h = 0
    def allocate():
        nonlocal calls
        i = calls
        calls += 1
        return i if i != denied else None
    def settle(item, observe=True):
        nonlocal h
        token, value = item
        events.append((token,16,value))
        if observe:
            h = ((h*33 + value)*33 + (value ^ 90)) & MASK
    original = []
    if (pending or n) and allocate() is None:
        return 0,0,calls,events,False
    for i in range(n):
        token=allocate()
        if token is None:
            for item in reversed(original): settle(item,pending)
            return 0,0,calls,events,False
        original.append((token,i))
    kept = []
    if pending and mode == 1:
        token=allocate()
        if token is None:
            for item in reversed(original): settle(item)
            return 1,h,calls,events,False
        settle((token,99))
    processed = min(n,steps)
    for i,item in enumerate(original[:processed]):
        if pending and mode == 2:
            t=allocate()
            settle(item)
            if t is not None: kept.append((t,i+32))
        elif keep & (1 << i):
            kept.append(item)
        else:
            settle(item,pending)
        if pending and kept:
            h = (h*33 + kept[-1][1]) & MASK
    if pending and mode == 3:
        contiguous = len(kept) == processed or processed == n
        h = (h * 33 + (21 if contiguous else 31)) & MASK
    for item in reversed(kept + original[processed:]):
        settle(item,pending)
    fault = not pending and mode != 0
    return int(not fault), (h if pending else (0 if fault else processed)), calls, events, fault


def cases(pending):
    modes = range(3) if pending else range(2)
    for n in range(7):
        for mask,steps,mode in product(range(1<<n),range(n+2),modes):
            yield n,mask,steps,mode,-1
    if pending:
        for n,mask,steps in product((0,3,7),(0,1,5,127),(0,1,2,5,8)):
            yield n,mask,steps,3,-1
    for n,mask,steps,mode,denied in product((0,5,9),(0,42,511),(0,3,10),modes,range(12)):
        yield n,mask,steps,mode,denied


def main(sanitize):
    total = reference = faults = 0
    cc = os.getenv('CC','cc')
    flags = ['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        for pending,entry in [(True,'compact_probe'),(False,'abandon')]:
            (tmp/'unit.c').write_bytes(subprocess.check_output([BINS/'nativeC','export',SOURCE,entry,'vive_probe']))
            exe=tmp/entry
            subprocess.run([cc,'-O2',*flags,'-I',CORE/'runtime','-I',tmp,HERE/'audit.c','-o',exe],check=True)
            histories=list(cases(pending))
            total += len(histories)
            text=''.join(' '.join(map(str,args))+'\n' for args in histories)
            input_file = tmp / 'histories.txt'
            input_file.write_text(text)
            with input_file.open() as stdin:
                rows = subprocess.check_output([exe], stdin=stdin, text=True).splitlines()
            for i,(args,row) in enumerate(zip(histories,rows,strict=True)):
                ok,h,calls,events,fault=expected(pending,*args)
                fields=row.split()
                assert list(map(int,fields[:3]))==[ok,h,calls],(entry,args,row,(ok,h,calls))
                assert [tuple(map(int,e.split(','))) for e in fields[3:]]==events,(entry,args,row,events)
                if i%131==0:
                    denial=['--deny-allocation',str(args[-1])] if args[-1]>=0 else []
                    ref=subprocess.run([BINS/'nativeC','reference',SOURCE,entry,*map(str,args[:4]),*denial],
                                       text=True,capture_output=True)
                    if fault:
                        assert ref.returncode == 1 and 'fault in value procedure' in ref.stderr,(args,ref)
                        faults+=1
                    else:
                        assert ref.returncode == 0 and json.loads(ref.stdout)=={'status':'ok' if ok else 'err','result':h if ok else None}
                        reference+=1
        illegal(tmp)
    print(f'{total} compaction custody histories, {reference} ordinary interpreter cases, {faults} interpreter faults and 8 static refusals passed')


def illegal(tmp):
    def rejected(label,args,locals_,lines,reason):
        f=tmp/(label+'.vive')
        f.write_text('import storage\nresource Pending data:owner\nproc bad in '+args+' ok = err =\n  locals '+locals_+'\n  '+'\n  '.join(lines)+'\nend\n')
        proc=subprocess.run([BINS/'vive','check',f],text=True,capture_output=True)
        assert proc.returncode==1 and reason in proc.stderr,(label,proc.stderr)
    for name,op in [('advance','compact.next cur x'),('retain','compact.keep cur y'),('close','compact.close v cur')]:
        args='cur:compact<owner> x?:owner y:owner v?:buffer<owner>'
        rejected('borrow_'+name,args,'r:ref<owner>',
                 ['compact.last r cur else fail',op+' else fail','fault','fail:','fault'],
                 'live read span or reference')
    rejected('old','v:buffer<owner> x?:owner','cur:compact<owner>',
             ['compact.open cur v','buffer.take v x else fail','fault','fail:','fault'],'not definitely live')
    rejected('held','cur:compact<owner> x:owner','w:word',
             ['compact.next cur x else fail','fault','fail:','fault'],'must be vacant')
    rejected('wrong','cur:compact<owner> x:word','w:word',
             ['compact.keep cur x else fail','fault','fail:','fault'],'expected owner')
    rejected('resource_drop','cur:compact<Pending>','w:word',['drop cur','fault'],'dispos')
    rejected('nested_ref','cur:compact<ref<owner>>','w:word',['fault'],'cannot be stored')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    main(p.parse_args().sanitize)
