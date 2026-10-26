"""Exercise fixed byte offsets against independent byte encoding and the Core machine."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
PACKED = CORE / 'bench/byte-views'
sys.path.insert(0, str(PACKED))
from packed import DATA, LAYOUTS, MAX

def octets(data):
    return ','.join(map(str, data)) or '-'

def fixture(work):
    programs = ['import storage']
    entries, read_cases, write_cases = [], [], []
    for width, order, layout in LAYOUTS:
        for tag, offset in enumerate(dict.fromkeys((0, 3, MAX-width, MAX-width+1, MAX))):
            read, write = f'read_{layout}_{tag}_ro', f'write_{layout}_{tag}'
            programs += [f'''proc {read} in src:bytes prior:word hit?:word out?:word ok = hit out err =
  bytes.read prior src {offset} {layout} -> found short
found:
  set hit 1
  jump done
short:
  set hit 0
done:
  set out prior
  return ok
end''', f'''proc {write} in dst:mutbytes prior:word value:word out?:word ok = out err =
  bytes.write dst {offset} {layout} value ?
  set out prior
  return ok
end''']
            entries.append((read,write,width,order,offset))
            ceiling = (1 << (8*width))-1
            values = sorted({0, min(0x123456,ceiling), ceiling, min(MAX,ceiling+1)})
            for n in range(len(DATA)+1):
                data=DATA[:n]; fits=offset+width <= n
                prior=0xa5+n
                got=int.from_bytes(data[offset:offset+width],order) if fits else prior
                read_cases.append(f'{read} {octets(data)} {prior} {int(fits)} {got}')
                for value in values:
                    ok=fits and value<=ceiling; after=bytearray(data)
                    if ok: after[offset:offset+width]=value.to_bytes(width,order)
                    write_cases.append(f'{write} {octets(data)} {prior} {value} {int(ok)} {octets(after)}')
    source=work/'fixed.vive'
    source.write_text('\n\n'.join(programs)+'\n')
    for suffix,rows in [('reads',read_cases),('writes',write_cases)]:
        (work/suffix).write_text('\n'.join(rows)+'\n')
    decls=[]; cases=[]
    for read,write,width,order,offset in entries:
        decls += [f'read_fn vive_{read};',f'write_fn vive_{write};']
        cases.append(f'{{vive_{read},vive_{write},{width},{int(order=="big")},UINT64_C({offset})}},')
    (work/'fields.h').write_text('\n'.join(decls+['static const field fields[] = {',*cases,'};']))
    return source,entries,len(read_cases),len(write_cases)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--core',type=Path,default=CORE)
    p.add_argument('--cc',default='cc')
    p.add_argument('--sanitize',action='store_true')
    p.add_argument('--out',type=Path)
    args=p.parse_args(); core=args.core.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work=args.out.resolve() if args.out else Path(tmp)
        work.mkdir(exist_ok=True,parents=True)
        source,entries,reads,writes=fixture(work)
        for driver,rows in [('Packed.lean','reads'),('packed-write.lean','writes')]:
            subprocess.run(['lake','env','lean','--run',PACKED/driver,source,work/rows],cwd=core,check=True)
        print(f'{reads} read and {writes} write reference cases',flush=True)
        units=[]
        for read,write,*_ in entries:
            for fn in (read,write):
                unit=work/(fn+'.c'); units.append(unit)
                with unit.open('w') as out:
                    subprocess.run([core/'.lake/build/bin/nativeC','export',source,fn,'vive_'+fn],stdout=out,check=True)
        flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-no-pie'] if args.sanitize else []
        for order in ([],['-U__BYTE_ORDER__']):
            exe=work/'host'
            subprocess.run([args.cc,'-std=c11','-O3',*flags,*order,'-I',core/'runtime','-I',work,
                            HERE/'host.c',*units,'-o',exe],check=True)
            subprocess.run([exe],check=True)

if __name__=='__main__': main()
