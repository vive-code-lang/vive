"""Check nested and split slice bounds, original backing pointers and resource settlement."""
from itertools import product
from pathlib import Path
import argparse
import os
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls

BINS=CORE/'.lake/build/bin'
SOURCE=HERE/'trace.vive'
MAX=2**64-1


def nested():
    cases=set()
    for n in range(7):
        for start in range(n+1):
            for count in range(n+1-start):
                for inner in range(count+1):
                    for length in range(count+1-inner):
                        for index in (0,1,max(0,length-1),length,MAX):
                            cases.add((n,start,count,inner,length,index,-1))
    for n in (0,1,4,9):
        for start,count,inner,length,index in product((0,1,n,n+1,MAX),(0,2,n,MAX),
                                                      (0,1,n,MAX),(0,2,n,MAX),(0,1,n,MAX)):
            cases.add((n,start,count,inner,length,index,-1))
    for denied in range(20):
        cases.add((17,2,12,3,6,2,denied))
    return sorted(cases)


def split_cases():
    for n in (0,1,3,6,11,17):
        edges=(*range(n+2),MAX)
        for start,end,mid in product(edges,repeat=3):
            yield n,start,end,mid,0,0,-1
    for denied in (-1,0,1):
        yield 5,0,5,2,0,0,denied


def answer(entry,args):
    n,a,b,c,d,i,denied=args
    calls=int(n>0)+(n if entry!='splits' else 0)
    blocked=0<=denied<calls
    count=min(n,max(0,denied-int(n>0))) if blocked else n
    events=[(k+1,16,k) for k in reversed(range(count))] if entry!='splits' else []
    if blocked:
        return 0,0,denied+1,events,False
    if entry=='slice_fault':
        return int(not n),0,calls,events,bool(n)
    def digest(h,*values):
        for x in values:
            h=(h*33+x)&MAX
        return h
    if entry=='splits':
        if a>b or b>n or c>b-a:
            return 0,0,calls,events,False
        right=b-a-c
        h=digest(c,right,(a+c-1)*29+5 if c else 17,max(0,c-1),
                 (a+c)*29+5 if right else 17,max(0,right-1))
        pos=max(0,min(c-a,b-a))
        return 1,digest(h,pos,int(a<=c<b)),calls,events,False
    if a+b>n:
        h=digest(7,97)
    elif c+d>b:
        h=digest(7,b,89)
    elif i>=d:
        h=digest(7,b,d,77)
    else:
        rank=a+c+i
        h=digest(7,b,d,rank,rank^90,rank,rank^90,rank,rank^90)
    return 1,h,calls,events,False


def refusals(tmp):
    common='pub proc bad in vec:Vector<word> mid:word ok = err =\n'
    cases={
        'wrong_window': ('pub proc bad in a:slice<word> b:slice<word> out?:slice<word>@a ok a b out err a b\n'
                         '  slice.open out b 0 0 else miss\n  return ok\nmiss:\n  return err\nend',
                         'must derive from'),
        'local_window': ('pub proc bad in root:slice<word> out?:slice<word>@root ok root out err root\n'
                         '  locals vec:Vector<word>\n  buffer.init vec 1 else miss\n'
                         '  slice.open out vec 0 0 else close\n  fault\nclose:\n  drop vec\nmiss:\n  return err\nend',
                         'must derive from'),
        'wrong_element': ('pub proc bad in a:slice<word> b:slice<word> out?:ref<word>@a ok a b out err a b\n'
                          '  slice.get out b 0 else miss\n  return ok\nmiss:\n  return err\nend',
                          'must derive from'),
        'stored': ('record Escape view:slice<word>\npub proc bad in x:Escape ok x err x\n  return ok\nend',
                   'borrowed slice cannot be stored'),
        'resize': (common+'  locals view:slice<word>\n  slice.open view vec 0 0 else miss\n'
                   '  buffer.reserve vec mid else miss\n  drop view\n  fault\nmiss:\n  fault\nend','live read span or reference'),
        'drop_parent': (common+'  locals view:slice<word> left:slice<word> right:slice<word>\n'
                        '  slice.open view vec 0 0 else miss\n  call slice_split_at<word> view mid left right else bad_split\n'
                        '  drop left\n  drop view\n  drop right\n  fault\nbad_split:\n  fault\nmiss:\n  fault\nend','live read span or reference'),
        'wrong_elem_type': (common+'  locals view:slice<word> r:ref<owner>\n  slice.open view vec 0 0 else miss\n'
                            '  slice.get r view 0 else miss\n  fault\nmiss:\n  fault\nend','expected ref<word>'),
        'move_view': (common+'  locals left:slice<word> right:slice<word>\n  slice.open left vec 0 0 else miss\n'
                      '  move left right\n  fault\nmiss:\n  fault\nend','borrowed values cannot be moved'),
    }
    for name,(body,reason) in cases.items():
        src=tmp/(name+'.vive')
        src.write_text('import std.owned_vector (Vector)\nimport std.slice (slice_split_at)\n'+body+'\n')
        r=subprocess.run([BINS/'vive','check',src],text=True,capture_output=True)
        assert r.returncode==1 and reason in r.stderr,(name,r.stderr)
    return len(cases)


def main(sanitize):
    faults=[(n,0,0,0,0,0,denied) for n in (0,1,7,17) for denied in (-1,*range(n+2))]
    total = fault_count = 0
    samples = []
    flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer'] if sanitize else []
    with tempfile.TemporaryDirectory() as folder:
        tmp=Path(folder)
        for k,(entry,runs,arity) in enumerate((('trace',nested(),6),('splits',list(split_cases()),4),('slice_fault',faults,1))):
            (tmp/'unit.c').write_bytes(subprocess.check_output([BINS/'nativeC','export',SOURCE,entry,'vive_entry']))
            exe=tmp/'audit'
            subprocess.run([os.environ.get('CC','cc'),'-O2','-std=c11',*flags,f'-DTRACE_ENTRY={k}',
                            '-I',CORE/'runtime','-I',tmp,HERE/'audit.c','-o',exe],check=True)
            raw=''.join(' '.join(map(str,v))+'\n' for v in runs)
            rows=subprocess.check_output([exe],input=raw,text=True).splitlines()
            for j,(args,row) in enumerate(zip(runs,rows,strict=True)):
                ok,h,calls,events,fault=answer(entry,args)
                words=row.split()
                got=[tuple(map(int,value.split(','))) for value in words[3:]]
                assert (list(map(int,words[:3])),got)==([ok,h,calls],events),(entry,args,row,ok,h,events)
                if j%199==0 or (entry=='slice_fault' and args[-1] in (-1,0,args[0]+1)):
                    call = Call(entry, args[:arity], h if ok else None, deny=args[-1], attempts=calls)
                    if fault:
                        p = subprocess.run([BINS/'nativeC', 'reference', SOURCE, entry, *map(str,call.run_args())],
                                           text=True, capture_output=True)
                        assert p.returncode == 1 and 'fault in procedure' in p.stderr, p.stderr
                        fault_count += 1
                    else:
                        samples.append(call)
            total+=len(runs)
        check_calls(SOURCE, samples, CORE)
        rejected=refusals(tmp)
    print(f'{total} nested, split and unwind histories with original backing and payload addresses, '
          f'{len(samples) + fault_count} reference cases ({fault_count} explicit faults), {rejected} lifetime refusals passed')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    main(parser.parse_args().sanitize)
