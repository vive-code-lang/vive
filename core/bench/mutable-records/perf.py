"""Link all three timed implementations against the original FFmpeg comparator object."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

here = Path(__file__).resolve().parent
issuer, evidence, out = map(Path,sys.argv[1:4])
library = Path(sys.argv[4]) if len(sys.argv)>4 else here.parents[1]
out.mkdir()
bins = issuer/'.lake/build/bin'
def run(argv,cwd=None):
    p=subprocess.run(argv,cwd=cwd,text=True,capture_output=True)
    if p.returncode: raise RuntimeError((list(map(str,argv)),p.returncode,p.stdout[-450:],p.stderr[-1500:]))
    return p.stdout

def write(name,value):
    (out/(name+'.json')).write_text(json.dumps(value,indent=2)+'\n')

source = library/'bench/mutable-records/borrowed.vive'
unit = run([bins/'nativeC','export',source,'borrowed_sort','vive_record_sort','--trust-foreign-module',source])
(out/'unit.c').write_text(unit)
cc=os.environ['CC']
flags=['-O3','-std=c11','-march=x86-64-v3']
run([cc,*flags,'-I',issuer/'runtime','-c',out/'unit.c','-o',out/'vive.o'])
link=json.loads((evidence/'native/official/stock/link.json').read_text())
work=Path(link['cwd'])
original=work/'libavformat/brstm.o'
run(['objcopy','--globalize-symbol=sort_offsets',original,out/'original-brstm.o'])
assert ' T sort_offsets' in run(['nm',out/'original-brstm.o'])
data=json.loads((evidence/'live-records/results.json').read_text())
samples={}
for label in ('natural','reversed','equal','high'):
    p=data['official/stock/'+label+'/file']['physical'][0]
    samples[label]=bytes.fromhex(p['before_with_eight_byte_neighbors'])[8:-8]
for label,n in [('heap-17',17),('heap-256',256)]:
    samples[label]=b''.join(struct.pack('<B3sI',i,bytes([i^17, i^85, i^240]),n-i+0x80000000) for i in range(n))
for name,keys in [('ascending-256', list(range(256))),
                  ('scrambled-256', [(i*137)%256 for i in range(256)]),
                  ('almost-256', list(range(256)))]:
    if name=='almost-256': keys[16],keys[231]=keys[231],keys[16]
    samples[name]=b''.join(struct.pack('<B3sI',i,bytes([i^17, i^85, i^240]),k+0x80000000) for i,k in enumerate(keys))
counts=[len(v)//8 for v in samples.values()]
assert counts==[6,6,6,6,17,256,256,256,256]
(out/'record_images.h').write_text('static const size_t record_counts[]={' + ','.join(map(str,counts)) + '};\nstatic const uint8_t record_images[][2048]={\n' +
    ',\n'.join('{'+','.join(map(str,raw))+'}' for raw in samples.values())+'\n};\n')
def digest(raw):
    values=[raw[i:i+8] for i in range(0,len(raw),8)]
    value=17
    for row in sorted(values,key=lambda r:int.from_bytes(r[4:],'little')):
        for byte in row:value=(131*value+byte)%(2**64)
    return value
gold={str(i):digest(v) for i,v in enumerate(samples.values())}
(out/'padding.S').write_text('.text\n.balign 64\n.fill 521,1,0x90\n.section .note.GNU-stack,"",@progbits\n')
run([cc,'-c',out/'padding.S','-o',out/'padding.o'])
rust=os.environ['RUSTC']
run([rust,'--edition=2021','-C','opt-level=3','-C','target-cpu=x86-64-v3','-C','panic=abort','--crate-type','staticlib',here/'cost.rs','-o',out/'rust.a'])
libdirs=[x for x in link['argv'] if x.startswith('-L')]
libs=link['argv'][next(i for i,x in enumerate(link['argv']) if x=='-lavdevice'):]
subjects,bindings,controls={},{},{}
for role in ('vive','libc','rust'):
    folder=out/role;folder.mkdir()
    define={'vive':['-DVIVE_SORT'],'libc':[],'rust':['-DRUST_SORT']}[role]
    run([cc,*flags,*define,'-I',out,'-c',here/'cost.c','-o',folder/'body.o'])
    extra={'vive':[out/'vive.o'],'rust':[out/'rust.a'],'libc':[]}[role]
    for layout in ('clock-first','clock-padded'):
        path=folder/layout
        padding=[] if layout=='clock-first' else [out/'padding.o']
        argv=[cc,*libdirs,*padding,folder/'body.o',*extra,out/'original-brstm.o',*libs,'-o',path]
        run(argv,work)
        key=role+'/'+layout
        subjects[key]=str(path)
        bindings[key]=dict(link=list(map(str,argv)),cwd=str(work),symbols=[l for l in run(['nm','-n',path]).splitlines() if l.endswith((' T record_work',' T sort_offsets'))])
        for i,name in enumerate(samples):
            value,elapsed=map(int,run([path,str(i),'1']).split())
            assert value==gold[str(i)] and elapsed>0,(key,name,value,gold[str(i)])
            controls[key+'/'+name]=[value,elapsed]
config=dict(candidate='vive',baselines=['libc','rust'],layouts=['clock-first','clock-padded'],labels=list(samples),
            case_sizes=counts,case_args=[[i] for i in range(len(samples))],seed=74931,min_pilot_service_ns=30000000,
            stage='mutable-record-clock',samples='mutable-record-samples',
            region='In-place record sort with the original compiled FFmpeg sort_offsets. Restore complete preimage and read complete digest outside each timed call.')
for key,v in [('subjects',subjects),('bindings',bindings),('digests',gold),('controls',controls),('clock-config',config)]:write(key,v)
write('profile',dict(source=run(['git','-C',library,'rev-parse','HEAD']).strip(),fixture=run(['git','-C',here,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
    rust=run([rust,'--version']).strip(),compiler=run([cc,'--version']).splitlines()[0],object=str(original),actor=link['actor'],
    records={k:v.hex() for k,v in samples.items()}))
print(len(controls),'complete record sort observations')
