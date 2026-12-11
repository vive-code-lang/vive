"""Compare ordinary octet-key hash and ordered maps with Rust 1.88."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from core.bench.host_oracle import check_history
from core.tests.integration.reference_cases import Call


def run(args,data=None):
    cmd=subprocess.run(list(map(str,args)),input=data,text=True,capture_output=True)
    if cmd.returncode: raise RuntimeError(f'{args}\n{cmd.stderr[-2000:]}\n{cmd.stdout[-500:]}')
    return cmd.stdout

def cases():
    data=set()
    for a,b in product(range(256),repeat=2):
        data.add((bytes([a,b]), bytes([b,a,a^128])))
    for n in range(5):
        for raw in product([0,1,127,128,255],repeat=n):
            keys=bytes(raw)
            for queries in (b'',keys[::-1],bytes([255,128,127,2,1,0,254])):
                data.add((keys,queries))
    for keys in [bytes(range(256)),bytes(reversed(range(256))),
                 bytes((37*i+19)&255 for i in range(256)),bytes(range(256))*2,
                 bytes([128,0,255,1])*32]:
        data.add((keys,bytes(reversed(range(256)))))
    return sorted(data)

def grade(issuer,out,compiled):
    out.mkdir();src=HERE/'collections.vive';bins=issuer/'.lake/build/bin'
    actual=run(['git','-C',issuer,'rev-parse','HEAD']).strip()
    if actual!=compiled:
        run(['git','-C',issuer,'diff','--quiet',actual,compiled,'--','core/Vive','core/runtime','core/std/structural_keys.vive'])
    checked=run([bins/'vive','check',src]).strip()
    version=run([os.environ['RUSTC'],'--version']).strip();assert version.startswith('rustc 1.88.0 ')
    run([os.environ['RUSTC'],'--edition=2021','-O',HERE/'collections.rs','-o',out/'stock'])
    rows=cases()
    tape=''.join(f'{k.hex() or "-"} {q.hex() or "-"}\n' for k,q in rows)
    (out/'cases.txt').write_text(tape);gold=run([out/'stock'],tape).splitlines()
    (out/'rust.txt').write_text('\n'.join(gold)+'\n')
    (out/'unit.c').write_text(run([bins/'nativeC','export',src,'collections','vive_octet_collections']))
    for label,flags in [('release',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        exe=out/label;run([os.environ['CC'],*flags,'-std=c11','-I',issuer/'runtime','-I',out,HERE/'collections.c','-o',exe])
        actual=run([exe],tape).splitlines();(out/(label+'.txt')).write_text('\n'.join(actual)+'\n')
        for i,(want,got) in enumerate(zip(gold,actual,strict=True)):
            assert want==got,(label,i,rows[i],want[:120],got[:120])
    samples = []
    for i, ((keys, queries), line) in enumerate(zip(rows, gold, strict=True)):
        if i % 521 and not (100 < len(keys) <= 256):
            continue
        size, encoded = line.split(" ")
        frame = bytes.fromhex(encoded)
        cap = 2 * len(keys) + 16 * len(queries) + 9 * min(256, len(keys))
        args = ("hex:" + keys.hex(), "hex:" + queries.hex(), "hex:" + "a5" * cap)
        after = frame + b"\xa5" * (cap - int(size))
        call = Call("collections", args, int(size), after=after, fuel=20_000_000)
        samples.append(((len(keys), len(queries), cap, size, *keys, *queries, *frame), call))
    count = check_history(issuer, src, out, samples)
    ref = f"{count} complete octet collection frames"
    result=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),issuer=compiled,checked=checked,rust=version,
                histories=len(rows),ordered_octet_pairs=65536,reference=ref,
                controls=['hash/tree insertion acceptance','borrowed lookup including misses','full pop_first sequence','unwritten output bytes'])
    (out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n');print(result)

if __name__=='__main__':grade(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),sys.argv[3])
