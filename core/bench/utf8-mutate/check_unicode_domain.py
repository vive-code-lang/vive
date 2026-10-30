"""Compare all scalar classes and original byte ranges with Rust 1.88."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys

from check import HERE, run


def grade(issuer, out):
    out.mkdir()
    cc=os.environ['CC']
    rust=out/'stock'
    native=issuer/'.lake/build/bin/nativeC'
    fixture=HERE/'unicode_space.vive'
    run([os.environ['RUSTC'],'--edition=2021','-O',HERE/'unicode_space.rs','-o',rust])
    for proc in ['white_scalar','trim_span']:
        (out/(proc+'.c')).write_text(run([native,'export',fixture,proc,'vive_'+proc]).stdout)
    domain=subprocess.check_output([rust,'domain'])
    encoded=subprocess.check_output([rust,'encoded'])
    (out/'rust-encoded.bin').write_bytes(encoded)
    assert len(domain)==0x110001 and domain.count(2)==25
    (out/'rust-domain.bin').write_bytes(domain)
    sample=['',' ', '\x0b','\u0085','\u00a0\u3000','\u1680中\u2003','\ufeffx\u180e',
            ' \tx\u2028  ', '\u3000'*8, 'y\u2000é\u200ax', '🙂\u2009🙂']
    bodies=[s.encode() for s in sample]+[('!'+s+'?').encode() for s in sample]+[b'\x80',b'\xed\xa0\x80']
    rows=[(method,lo,hi,body) for body in bodies for lo,hi in product(range(len(body)+1),repeat=2) for method in range(1,6)]
    tape=''.join(f'{method} {lo} {hi} {raw.hex() or "-"}\n'for method,lo,hi,raw in rows)
    (out/'span-cases.txt').write_text(tape)
    stock=run([rust,'spans'],tape).stdout
    (out/'rust-spans.txt').write_text(stock)
    hdr=HERE.parent/'owned-octets/observer.h'
    for name,flags in [('release',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        exe=out/name
        run([cc,*flags,'-std=c11','-DOBSERVE_SLICES','-include',hdr,'-I',issuer/'runtime',
             out/'white_scalar.c',out/'trim_span.c',HERE/'unicode_domain.c','-o',exe])
        actual=subprocess.check_output([exe,'domain'])
        (out/(name+'-domain.bin')).write_bytes(actual)
        assert actual==domain
        ends=subprocess.check_output([exe,'ends'],input=encoded)
        (out/(name+'-ends.bin')).write_bytes(ends)
        assert ends==domain
        result=run([exe,'spans'],tape).stdout
        (out/(name+'-spans.txt')).write_text(result)
        assert result==stock
    frames=stock.splitlines()
    result=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).stdout.strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).stdout.strip(),
                rust=run([os.environ['RUSTC'],'--version']).stdout.strip(),valid=domain.count(1)+domain.count(2),
                whitespace=domain.count(2),rejected=domain.count(0),span_histories=len(frames),live_spans=sum(f!='-' for f in frames),
                decoded_both_ends=domain.count(1)+domain.count(2),empty_spans=sum(f.endswith(' 0') for f in frames),origin='Each accepted native span was opened last from the original allocation, with its Rust byte offset and count; empty slices kept their exact checked offset.')
    (out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)


if __name__=='__main__':
    grade(*map(Path,sys.argv[1:]))

