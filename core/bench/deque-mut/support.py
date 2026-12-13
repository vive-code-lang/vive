"""Compile both native clients and replay the same allocation trace with each."""
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SHARED = HERE.parent/'linked-extract'
sys.path.insert(0,str(SHARED))
from replay import check_events, run, tape, unpack


def receivers(issuer, out, source, entry, symbol, rust_source):
    bins = issuer/'.lake/build/bin'
    checked = run([bins/'vive','check',source]).strip()
    (out/'unit.c').write_text(run([bins/'nativeC','export',source,entry,symbol]))
    programs = []
    for name, flags in [('release',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        exe = out/name
        run([os.environ['CC'],*flags,'-std=c11','-DVIVE_OWNER_TRACE_CAPACITY=128',
             '-Dvive_extract_case='+symbol,'-I',issuer/'runtime','-I',out,SHARED/'native.c','-o',exe])
        programs.append(exe)
    rust = run([os.environ['RUSTC'],'--version']).strip()
    assert rust.startswith('rustc 1.88.0 ')
    stock = out/'stock'
    run([os.environ['RUSTC'],'--edition=2021','-O',rust_source,'-o',stock])

    def native(rows):
        data = tape(rows)
        release, fatal = [run([exe],data) for exe in programs]
        assert release==fatal
        return [unpack(line) for line in release.splitlines()]

    return native,stock,checked,rust
