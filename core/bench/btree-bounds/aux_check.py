"""Compare complete first auxiliary key/value bytes to Rust76 MemoryNodeStore::iterate_aux."""
import argparse
import os
from pathlib import Path
import random
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]


def hexfield(b):return b.hex() or '-'


def datasets():
    keys=[b'',b'\0',b'\0\0',b'\0\xff',b'a',b'a\0',b'a\0\0',b'a\xff',b'abcde',
          b'abcdefgh',b'abcdefgh\0',b'abcdefgh\xff',b'abcdefgi',b'\xff',b'\xff\0',
          b'\xff\xff',b'\xff'*8,b'\xff'*9]
    records=[(tag,key,bytes([tag,i,255,0]) if i%4 else b'')
             for tag in (0,2,255) for i,key in enumerate(keys)]
    yield [],[b'',b'x',b'\xff']
    for order in range(3):
        rows=records.copy()
        if order==1:rows.reverse()
        if order==2:random.Random(76).shuffle(rows)
        rows.extend([(2,b'a',b'last\0value'),(255,b'\xff\xff',b''),(2,b'',b'new empty-key value')])
        prefixes=set(keys)|{k[:1] for k in keys}|{b'ab',b'abcdef',b'abcdefh',b'\x01',b'\xff'*10}
        yield rows,sorted(prefixes)
    rows=[(i%4,bytes([i//64,255,i%64,0,i]),bytes([i,255-i])) for i in range(193)]
    random.Random(239).shuffle(rows)
    yield rows,[b'',b'\0',b'\1\xff',b'\2\xff',b'\4',b'\xff',rows[19][1],rows[38][1][:3]]


def main(a):
    ordinary=[]; native=[]; wanted=[]; extra=[]
    for rows,prefixes in datasets():
        wire=b''.join(bytes([tag,len(key),len(value)])+key+value for tag,key,value in rows)
        resident={(tag,key):value for tag,key,value in rows}
        for kind in (0,1,2,3,255):
            for prefix in prefixes:
                line=f'{hexfield(wire)} {hexfield(prefix)} {kind}'
                first=next(((key,resident[tag,key]) for tag,key in sorted(resident) if tag==kind and key.startswith(prefix)),None)
                image=(bytes([len(first[0]),len(first[1])])+first[0]+first[1]) if first else b''
                ordinary.append(line);wanted.append(hexfield(image))
                native.append(line+' '+str(len(image)))
                if first:extra.append((line+' '+str(len(image)-1),'ERR'))
    extra.extend([('00 - 0 16','ERR'),('02030061 - 2 16','ERR'),('- - 256 16','ERR')])
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d);unit=tmp/'aux.c';exe=tmp/'aux'
        unit.write_bytes(subprocess.check_output([CORE/'.lake/build/bin/nativeC','export',HERE/'aux.vive','aux_first','vive_aux_first']))
        flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer'] if a.sanitize else []
        subprocess.run([os.getenv('CC','cc'),'-std=c11','-O2',*flags,'-I',CORE/'runtime',unit,HERE/'aux_host.c','-o',exe],check=True)
        def run(exe,lines):
            return subprocess.check_output([exe],input='\n'.join(lines)+'\n',text=True).splitlines()
        stock=run(a.oracle,ordinary)
        got=run(exe,native+[line for line,_ in extra])
        for i,(reference,observed,expected) in enumerate(zip(stock,got[:len(stock)],wanted,strict=True)):
            assert reference==observed==expected,(i,ordinary[i],reference,observed,expected)
        assert got[len(stock):]==[result for _,result in extra]
    print(f'{len(stock)} complete first keys/payloads matched linked Rust76 MemoryNodeStore and independent order; '
          f'{len(extra)} short, malformed or out-of-domain refusals preserved destination and count')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--oracle',type=Path,required=True)
    p.add_argument('--sanitize',action='store_true')
    main(p.parse_args())
