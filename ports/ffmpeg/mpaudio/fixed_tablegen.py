"""Build numeric lookup data for the standalone fixed Layer III requantizer."""
import argparse
import math
from pathlib import Path
import struct

# Table equations from FFmpeg n8.1.1 mpegaudio_tablegen.h and
# mpegaudiodec_common_tablegen.h (LGPL-2.1-or-later). Only the standalone
# decoder needs these tables. The registered decoder can borrow its own.
QUARTERS = (1.,1.18920711500272106672,math.sqrt(2.),1.68179283050742908606)
LEVELS = 8207


def fixed_tables(byteorder='little'):
    order='<' if byteorder=='little' else '>'
    power=[v*math.cbrt(v) for v in range(16)]
    small=bytearray()
    for exponent in range(512):
        scale=math.ldexp(QUARTERS[exponent&3],exponent//4-72)/1.759
        vals=[min(0xffffffff,round(p*scale)) for p in power]
        small+=struct.pack(order+'16I',*vals)
    shifts=bytearray(4*LEVELS); mantissas=bytearray(4*len(shifts))
    for value in range(1,LEVELS):
        base=(value/1.759)*math.cbrt(value)
        for r,scale in enumerate(QUARTERS):
            fraction,exponent=math.frexp(base*scale)
            i=4*value+r; shifts[i]=(103-exponent)&255
            struct.pack_into(order+'I',mantissas,4*i,round(math.ldexp(fraction,31)))
    # Values 0..3 are never consulted for escape magnitudes. The pinned
    # initializer leaves zero at index 0 and computes exponent 103 at 1..3.
    shifts[1:4]=bytes([103]*3)
    return bytes(small),bytes(shifts),bytes(mantissas)


def mdct_windows(byteorder='little'):
    rows=[[0]*40 for _ in range(8)]
    for i in range(36):
        for block in range(4):
            if block==2 and i%3!=1: continue
            value=math.sin(math.pi*(i+.5)/36)
            if block==1 and i>=18:
                value=0. if i>=30 else math.sin(math.pi*(i-18+.5)/12) if i>=24 else 1.
            if block==3 and i<18:
                value=0. if i<6 else math.sin(math.pi*(i-6+.5)/12) if i<12 else 1.
            value*=.5*1.759/math.cos(math.pi*(2*i+19)/72)
            index=i//3 if block==2 else i+(2 if i>=18 else 0)
            rows[block][index]=int(value/32*(1<<32)+.5)
    for block in range(4):
        rows[block+4]=[-x if i%2 else x for i,x in enumerate(rows[block])]
    return struct.pack(('<' if byteorder=='little' else '>')+'320i',*(x for row in rows for x in row))


def emit_c(out):
    tables=(*fixed_tables(),mdct_windows())
    with out.open('w') as f:
        f.write('/* Generated fixed Layer III numeric data; all decoding is checked Vive. */\n#include <stdint.h>\n')
        for name,data in zip(('small','shifts','mantissas','windows'),tables,strict=True):
            f.write(f'const uint8_t mpa_{name}[{len(data)}] = {{\n')
            for i in range(0,len(data),32): f.write('  '+','.join(map(str,data[i:i+32]))+',\n')
            f.write('};\n')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',type=Path,required=True)
    emit_c(p.parse_args().out)
