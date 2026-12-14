"""Exercise dense insertion, stable/swap removal, aliases and resource custody."""
import argparse
from itertools import product
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BINS=CORE/'.lake/build/bin'
NATIVE = BINS / 'nativeC'
SOURCE=HERE/'shift.vive'
MASK=2**64-1

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls, check_owner_calls


def expected(case, deny):
    n, spare, op, index = case
    calls=0
    h=0
    events=[]
    tokens={}
    items=[]

    def alloc():
        nonlocal calls
        allocation=calls
        calls+=1
        return allocation if allocation!=deny else None

    def add(id_):
        token=alloc()
        if token is None:return False
        tokens[id_]=token
        return True

    def settle(id_):
        nonlocal h
        events.append((tokens[id_],16,id_))
        h=((h*33+id_)*33+(id_^90)) & MASK

    def finish(ok):
        for id_ in reversed(items):settle(id_)
        return int(ok),h if ok else 0,calls,events

    cap=n+spare
    if cap and alloc() is None:return finish(False)
    for id_ in range(n):
        if not add(id_):return finish(False)
        items.append(id_)
    if op in (2,3):
        if index<n:
            h=1
            if op==3:items[index],items[-1]=items[-1],items[index]
            settle(items.pop(index if op==2 else -1))
    else:
        if not add(99):return finish(False)
        can_insert=index<=n
        if can_insert and n==cap:
            if op==1:can_insert=False
            elif alloc() is None:
                if op==4:
                    assert alloc() is not None
                    h=2
                else:can_insert=False
        if can_insert:
            items.insert(index,99)
            if h==0:h=1
        else:settle(99)
    return finish(True)


def cases():
    for n in (0,1,2,4,5,9):
        for spare,op,index in product((0,1),range(5),(*range(n+2),MASK)):
            yield n,spare,op,index,-1
    for spare,op,index,deny in product((0,1),range(5),(0,2,4,5),range(8)):
        yield 4,spare,op,index,deny


def illegal(tmp):
    def check(name, signature, body, reason):
        path = tmp / (name + ".vive")
        path.write_text("import std.vector_storage (vector_insert_reserved)\n"
                        "import std.vector_indexed (vector_remove)\n"
                        f"pub fn bad edit vec:buffer<owner>{signature}\n" + body)
        p = subprocess.run([BINS / "vive", "check", path], capture_output=True, text=True)
        assert p.returncode == 1 and reason in p.stderr, (name, p.stderr)

    blocked = "live read span or reference"
    take = ", take item:owner ! item"
    insert = "  vector_insert_reserved<owner>(edit vec, 0, move item)?\n"
    remove = "  invoke vector_remove vec 0 item ?\n"
    loan = "  let r:&owner\n  buffer.borrow r vec 0 ?\n  using r\n"
    check("borrow_insert", take, loan + insert, blocked)
    check("borrow_remove", " -> item:owner", loan + remove, blocked)
    check("held", take, "  using r := &item\n" + insert, blocked)
    check("occupied", ", item:owner", remove, "must be vacant")
    check("type", ", take item:word ! item", insert, "expected owner")


def main(sanitize):
    histories=list(cases())
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t)
        (tmp/'unit.c').write_bytes(subprocess.check_output([NATIVE,'export',SOURCE,'shift','vive_shift']))
        exe=tmp/'trace'
        flags=['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
        cc=os.environ.get('CC','cc')
        subprocess.run([cc,'-O2','-std=c11',*flags,'-I',CORE/'runtime','-I',tmp,HERE/'audit.c','-o',exe],check=True)
        refs = check_owner_calls(CORE, SOURCE, "shift", exe, histories, expected)
        alias=tmp/'alias.c'
        alias.write_bytes(subprocess.check_output([NATIVE,'export',SOURCE,'index_alias','vive_alias']))
        with alias.open('a') as f:
            f.write('\n#include <assert.h>\nint main(void) { uint64_t h; for(uint64_t i=0;i<3;++i) { assert(vive_alias(i,&h) && h==i*257+51); } assert(!vive_alias(3,&h) && !vive_alias(UINT64_MAX,&h)); }\n')
        subprocess.run([cc,'-O2',*flags,'-I',CORE/'runtime',alias,'-o',tmp/'alias'],check=True)
        subprocess.run([tmp/'alias'],check=True)
        calls = [Call("index_alias", (i,), i * 257 + 51 if i < 3 else None)
                 for i in (0, 1, 2, 3, MASK)]
        check_calls(SOURCE, calls, CORE)
        illegal(tmp)
    print(f'{len(histories)} original-pointer traces, {refs} reference runs, 5 scalar alias cases and 5 invalid type/loan cases passed')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    main(parser.parse_args().sanitize)
