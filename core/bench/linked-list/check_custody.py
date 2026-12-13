"""Follow original resource allocations through list edits and two-arena transfers."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BINS=CORE/'.lake/build/bin'
SOURCE=HERE/'custody.vive'
MASK=2**64-1


def expected(mode,denied):
    calls=0
    events=[]
    tokens={}
    h=0

    def allocate():
        nonlocal calls
        i=calls
        calls+=1
        return i if i!=denied else None

    def fold(x):
        nonlocal h
        h=(h*33+x)&MASK

    def settle(id_):
        events.append((tokens[id_],16,id_))
        fold(id_)
        fold(id_^90)

    def fail():
        for id_ in tokens:
            settle(id_)
        return 0,0,calls,events

    def grow():
        refused=False
        for _ in range(2):
            if allocate() is None:
                refused=True
                assert allocate() is not None
        return refused

    def split():
        return allocate() is not None and allocate() is not None

    if not split():  # Initial link and element allocations.
        return fail()
    for id_ in (0,1,2,3,77):
        allocation=allocate()
        if allocation is None:
            return fail()
        tokens[id_]=allocation

    h=2 if grow() else 1
    settle(2)
    fold(3 if mode%2==0 else 77)
    if split():
        fold(1)
    else:
        assert split()
        fold(2)
    at=(2,2,1,3)[mode]
    # At one or three, the original large arena receives the single node
    # without growing. Equal halves grow the newly allocated two-slot arena.
    fold(2 if at==2 and grow() else 1)
    original=[0,1,77,3]
    rotated=original[at:]+original[:at]
    for id_ in (rotated[0],rotated[-1],*rotated[1:-1]):
        settle(id_)
    return 1,h,calls,events


def main(sanitize):
    cases=[(mode,deny) for mode in range(4) for deny in range(-1,18)]
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t)
        (tmp/'unit.c').write_bytes(subprocess.check_output([BINS/'nativeC','export',SOURCE,'list_custody','vive_custody']))
        exe=tmp/'trace'
        flags=['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
        # Use the same forced-relocation and original allocation identity audit as the map.
        subprocess.run([os.environ.get('CC','cc'),'-O2','-std=c11',*flags,'-I',CORE/'runtime','-I',tmp,
                        CORE/'bench/ordered/custody_audit.c','-o',exe],check=True)
        data=''.join(f'{mode} {deny}\n' for mode,deny in cases)
        rows=subprocess.check_output([exe],input=data,text=True).splitlines()
        assert len(rows)==len(cases)
        for (mode,deny),line in zip(cases,rows):
            fields=line.split()
            ok,h,calls,events=expected(mode,deny)
            got_events=[tuple(map(int,event.split(','))) for event in fields[3:]]
            assert (list(map(int,fields[:3])),got_events)==([ok,h,calls],events),(mode,deny,fields,events)
            options=['--deny-allocation',str(deny)] if deny>=0 else []
            ref=json.loads(subprocess.check_output([BINS/'nativeC','reference',SOURCE,'list_custody',str(mode),*options]))
            assert ref=={'status':'ok' if ok else 'err','result':h if ok else None},(mode,deny,ref)
        root=(f'import "{os.path.relpath(SOURCE,tmp)}" (ListPending)\n'
              'import std.linked_list (LinkedList, ListCursor, ListVisit, list_cursor_open, list_cursor_step)\n')
        forbidden={
          'discard':('proc bad in list:LinkedList<ListPending> ok - err -\n  drop list\n  return ok\nend','no implicit disposer'),
          'reuse':('proc bad in cur:ListCursor<ListPending> rev:word ok = err =\n'
                   '  locals visit:ListVisit<ListPending> item:ListPending\n'
                   '  call list_cursor_open<ListPending> cur visit item else miss\n'
                   '  call list_cursor_step<ListPending> cur rev else miss\n'
                   'miss:\n  return err\nend','is not definitely live'),
        }
        for name,(body,reason) in forbidden.items():
            path=tmp/f'{name}.vive';path.write_text(root+body+'\n')
            p=subprocess.run([BINS/'vive','check',path],capture_output=True,text=True)
            assert p.returncode==1 and reason in p.stderr,(name,p.stderr)
    print(f'{len(cases)} original-pointer and allocation-refusal list traces match reference and Python; outstanding resources and visits reject invalid disposal/reuse')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    main(parser.parse_args().sanitize)
