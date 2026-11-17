"""Independent PVF headers and PCM payloads."""
import struct
from pcm.format.header_fixtures import signal, codec


def score(prefix):return 100 if prefix.startswith(b'PVF1\n') else 0


def inputs(out):
    rows={}
    def add(name,wire,c=None,decoded=None):
        p=out/(name+'.pvf');p.write_bytes(wire);rows[name]=(p,c,decoded)
    for b in (8,16,24,32,64):
        raw,decoded=signal(b,True,True,False,2,4113);add('native-'+str(b),f'PVF1\n2 16000 {b}\n'.encode()+raw,codec(b,True,True,False),decoded)
    raw,pcm=signal(16,True,True,False,2,4113);magic=b'PVF1\n'
    for name,desc in [('tabs',b'\t2\t8000\t16\n'),('signed',b'+2 +8000 +16\n'),('attached-signs',b'2+8000+16\n'),
                      ('valid-with-tail',b'2 8000 16x trailing\n'),('long-valid',b'2 8000 16'+b'x'*300+b'\n'),
                      ('crlf',b'2 8000 16\r\n'),('cr-only',b'2 8000 16\r'),('nul-line',b'2 8000 16\0'),
                      ('wrapped-i32',b'4294967298 8000 16\n'),('negative-wrap',b'-4294967294 8000 16\n')]:
        add(name,magic+desc+raw,'pcm_s16be',pcm)
    for name,desc in [('channels-0',b'0 8000 16'),('channels-513',b'513 8000 16'),('negative-ch',b'-1 8000 16'),
                      ('rate-zero',b'2 0 16'),('rate-negative',b'2 -1 16'),('bits-zero',b'2 8000 0'),('bits-negative',b'2 8000 -1'),
                      ('depth-maximum',b'1 8000 4194303'),('depth-over',b'1 8000 4194304'),('unknown-40',b'2 8000 40'),
                      ('absent-third',b'2 8000'),('bad-first',b'x 8000 16'),('long-truncated',b' '*25+b'2 8000 16'),
                      ('separate-extra',b'2 8000.5 16'),('signed-overflow',b'-99999999999999999999 8000 16')]:add(name,magic+desc+b'\n'+raw)
    shape,_=signal(16,True,True,False,1,2);add('channels-512',magic+b'512 8000 16\n'+shape*512)
    add('wrong-magic',b'PVF2\n2 8000 16\n'+raw);add('cr-at-magic',b'PVF1\r2 8000 16\n'+raw);add('magic-only',magic)
    return rows
