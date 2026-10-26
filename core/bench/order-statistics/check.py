"""Check in-place sorting, selection partitions, identity and deterministic fallbacks."""
import argparse
from collections import Counter
import itertools
import os
from pathlib import Path
import random
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
MAX=2**64-1


def histories():
    for n in range(7):
        for seq in itertools.product(range(3),repeat=n):
            data=bytes(seq)
            yield data,0,0
            for nth in range(n+1):
                yield data,1,nth
    for n in (7,15,16,17,23,32,63,64,65,127,257,513):
        rng=random.Random(77+n)
        variants=(bytes(i%256 for i in range(n)),bytes(i%256 for i in reversed(range(n))),
                  bytes(n),bytes(i%5 for i in range(n)),rng.randbytes(n),
                  bytes(min(i,n-1-i)%256 for i in range(n)),
                  bytes([*(i%256 for i in range(0,n,2)),*(i%256 for i in range(1,n,2))]))
        for data in variants:
            for op in (0,2):
                yield data,op,0
            for op in (1,3):
                for nth in sorted({0,1,n//4,n//2,3*n//4,n-1,n,n+1,MAX}):
                    yield data,op,nth


def heap_histories():
    inputs = [bytes(seq) for n in range(7) for seq in itertools.product(range(3), repeat=n)]
    for n in (7, 15, 16, 17, 63, 64, 65, 127, 257, 513):
        inputs.extend((random.Random(n).randbytes(n), bytes(i % 4 for i in range(n)),
                       bytes((n-i) % 256 for i in range(n)), bytes(n)))
    for data in inputs:
        yield data, 4, 0
        yield data, 5, 0
    for n in (0,1,2,3,7,16,65):
        data = bytes(i * 37 % 11 for i in range(n))
        bounds = {*range(min(n+2,8)), n//2, n, n+1, 2**32-1}
        for first, end in itertools.product(sorted(bounds), repeat=2):
            yield data, 6, (first << 32) | end


def main(sanitize):
    base=list(histories())
    previous=len(base)*2
    base.extend(heap_histories())
    cases=[(own,op,nth,data) for data,op,nth in base for own in (0,1)]
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t)
        for dependency in ('owned_vector.vive','rearrange.vive','binary_heap.vive'):
            shutil.copy(CORE/'std'/dependency,tmp)
        source=tmp/'order.vive'
        source.write_text((CORE/'std/order_statistics.vive').read_text()+'\n'+(HERE/'trace.inc').read_text())
        for entry,name in (('word_trace','words'),('owner_trace','owners')):
            c=tmp/f'{name}.c'
            c.write_bytes(subprocess.check_output([CORE/'.lake/build/bin/nativeC','export',source,entry,'vive_'+entry]))
        exe=tmp/'verify'
        flags=['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
        subprocess.run([os.environ.get('CC','cc'),'-O2','-std=c11',*flags,'-I',CORE/'runtime','-I',tmp,
                        HERE/'driver.c',HERE/'track.c',tmp/'words.c','-o',exe],check=True)
        inputs=''.join(f'{own} {op} {nth} {data.hex() or "-"}\n' for own,op,nth,data in cases)
        rows=subprocess.check_output([exe],input=inputs,text=True).splitlines()
        assert len(rows)==len(cases)
        reference=[]
        for i,((own,op,nth,data),row) in enumerate(zip(cases,rows)):
            status,hex_out,*tokens=row.split()
            out=bytes.fromhex(hex_out) if hex_out!='-' else b''
            start, end = nth >> 32, nth & 0xffffffff
            valid = start <= end <= len(data) if op == 6 else op in (0,2,4,5) or nth < len(data)
            assert int(status)==valid and Counter(out)==Counter(data),(i,status,len(data))
            if not valid:
                assert out==data
            elif op == 4:
                assert all(out[(i-1)//2] >= out[i] for i in range(1,len(out)))
            elif op == 6:
                assert out == data[:start] + bytes(sorted(data[start:end])) + data[end:]
            elif op in (0,2,5):
                assert out==bytes(sorted(data)),(op,data,out)
            else:
                pivot=sorted(data)[nth]
                assert out[nth]==pivot and all(v<=pivot for v in out[:nth]) and all(v>=pivot for v in out[nth+1:]),(op,nth,data,out)
            if own:
                ids=list(map(int,tokens))
                assert sorted(ids)==list(range(len(data))) and bytes(data[j] for j in ids)==out
                if not valid:
                    assert ids==list(range(len(data)))
                elif op == 6:
                    assert ids[:start] == list(range(start)) and ids[end:] == list(range(end,len(data)))
            if (i%797==0 and len(data)<66) or (17<=len(data)<=65 and nth==len(data)//2 and op==3 and i%5==0):
                serial=lambda xs: ','.join(map(str,xs)) or '-'
                reference.append(f'{"owner_trace" if own else "word_trace"} {op} {nth} {serial(data)} {status} {serial(out)}')
        file=tmp/'cases';file.write_text('\n'.join(reference)+'\n')
        subprocess.run(['lake','env','lean','--run',HERE/'Reference.lean',source,file],cwd=CORE,check=True)
    print(f'{previous} order and {len(cases)-previous} heap word/owning traces, {len(reference)} reference cases, original pointers and zero allocations during conversion or sorting passed')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    main(parser.parse_args().sanitize)
