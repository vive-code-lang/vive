"""Compare every delivered auxiliary callback with the original Rust76 MemoryNodeStore."""
import argparse
import os
from pathlib import Path
import random
import subprocess
import tempfile

from aux_check import CORE, HERE, datasets, hexfield

NEVER = 2**64 - 1


def corpora():
    yield from datasets()
    stem = b'\xff' * 64
    keys = [stem + i.to_bytes(2,'big') for i in range(99)]
    rows = [(tag,k,bytes([tag,i,0,255])) for tag in (0,2,255) for i,k in enumerate(keys)]
    random.Random(76).shuffle(rows)
    yield rows, [b'',stem[:1],stem,stem+b'\0',keys[31],stem+b'\x01',stem+b'\xff',b'\0']


def oracle(records,cap,fail_at):
    image = bytearray()
    status = calls = 0
    for i,row in enumerate(records):
        calls += 1
        if len(row)>cap-len(image):
            status = 2
            break
        image.extend(row)
        if i==fail_at:
            status = 1
            break
    return f'{status} {calls} {len(image)} {hexfield(image)}', status


def check(args):
    lines, wanted = [], []
    counts = [0,0,0]
    for rows,prefixes in corpora():
        encoded=b''.join(bytes((tag,len(k),len(v)))+k+v for tag,k,v in rows)
        store={(tag,k):v for tag,k,v in rows}
        for kind in (0,1,2,3,255):
            for prefix in prefixes:
                records=[bytes((len(k),len(v)))+k+v for (tag,k),v in sorted(store.items())
                         if tag==kind and k.startswith(prefix)]
                total=sum(map(len,records))
                configs={(total,NEVER),(total+3,0),(total+3,2),(total+3,len(records))}
                if records:
                    configs.update(((0,NEVER),(total-1,NEVER),(len(records[0]),NEVER),
                                    (max(0,len(records[0])-1),0),(total,len(records)-1)))
                leader=f'{hexfield(encoded)} {hexfield(prefix)} {kind}'
                for cap,fail_at in sorted(configs):
                    expect,status=oracle(records,cap,fail_at)
                    counts[status]+=1
                    lines.append(f'{leader} {cap} {fail_at}')
                    wanted.append(expect)
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d);unit=tmp/'unit.c';exe=tmp/'scan'
        unit.write_bytes(subprocess.check_output([CORE/'.lake/build/bin/nativeC','export',HERE/'aux.vive',args.entry,'vive_aux_scan']))
        flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer'] if args.sanitize else []
        subprocess.run([os.getenv('CC','cc'),'-std=c11','-O2',*flags,'-DFULL_SCAN','-I',CORE/'runtime',unit,HERE/'aux_host.c','-o',exe],check=True)
        def run(binary, words):
            return subprocess.check_output([binary],input='\n'.join(words)+'\n',text=True).splitlines()
        for i,(native,stock,expected) in enumerate(zip(run(exe,lines),run(args.oracle,lines),wanted,strict=True)):
            assert native==stock==expected,(i,native,stock,expected)
        extra=['00 - 0 16 0','02030061 - 2 16 0','- - 256 16 0','020103616263 - 2 12 0']
        assert run(exe,extra)==['ERR']*len(extra)
    print(f'{len(lines)} complete Rust76 callback traces: {counts[0]} normal, {counts[1]} immediate callback errors, '
          f'{counts[2]} short destinations; {len(extra)} malformed inputs preserved outputs')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--oracle',type=Path,required=True)
    p.add_argument('--sanitize',action='store_true')
    p.add_argument('--entry',choices=('aux_scan','aux_scan_range'),default='aux_scan')
    check(p.parse_args())
