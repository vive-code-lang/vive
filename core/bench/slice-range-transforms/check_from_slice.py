"""Compare complete destination/source bits with stock Rust slice::copy_from_slice."""
from itertools import product
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

here=Path(__file__).resolve().parent
issuer,out=map(Path,sys.argv[1:])
out.mkdir()
bins=issuer/'.lake/build/bin'
maximum=2**64-1
patterns={'word':[0,maximum,1<<63,0xf0d01234],'f32':[0x7f800001,0xffc01234,0x80000000,1,0xff800000],
          'f64':[0x7ff0000000000001,0xfff8123456789abc,1<<63,1,0xfff0000000000000]}

def run(argv,data=None):
    p=subprocess.run(argv,input=data,text=True,capture_output=True)
    if p.returncode: raise RuntimeError((list(map(str,argv)),p.returncode,p.stderr[-1200:],p.stdout[-600:]))
    return p.stdout

def tape(rows):
    return ''.join(' '.join(map(str,row))+'\n' for row in rows)

def packed(values):
    return b''.join(struct.pack('<Q',v) for v in values)

rust=os.environ['RUSTC']
version=run([rust,'--version']).strip()
assert version.startswith('rustc 1.88.0 ')
run([rust,'--edition=2021','-O',here/'copy_from.rs','-o',out/'stock'])
summary={}
fixture=(here.parent/'slice-join/bulk/case.vive.in').read_text()
for kind,bits in patterns.items():
    path=out/kind;path.mkdir()
    src=path/'copy.vive'
    lib=os.path.relpath(here.parents[1]/'std/slice_range_transfer.vive',path)
    tail=(here/'copy_from.vive.in').read_text().replace('@COPY@','vector_copy_from_'+('words' if kind=='word' else kind))
    convert={'word':'set item bits','f32':'fp.from_bits item bits else discard','f64':'fp.from_bits item bits'}[kind]
    src.write_text(('import '+lib+'\n'+fixture+'\n'+tail).replace('@T@',kind).replace('@FROM_BITS@',convert)
                   .replace('@TO_BITS@','set bits item' if kind=='word' else 'fp.bits bits item'))
    checked=run([bins/'vive','check',src]).strip()
    (path/'unit.c').write_text(run([bins/'nativeC','export',src,'copy_case','vive_copy_case']))
    for name,flags in [('release',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        run([os.environ['CC'],*flags,'-std=c11','-I',issuer/'runtime',here/'copy_from.c',path/'unit.c','-o',path/name])
    cases=[]; oracle=[]; references=[]; counts=[0,0,0]
    for n,m in product((0,1,4,16),(0,1,6,16)):
        dst=[bits[i%len(bits)] for i in range(n)]
        src_bits=[bits[-1-i%len(bits)] for i in range(m)]
        views={(0,0),(0,m),(m,0),(m+1,0),(maximum,1),(0,maximum)}
        if m: views.update({(1,m-1),(0,1)})
        for lo,count in sorted(views):
            intervals={(0,n),(0,count),(n,n),(n+1,n+1),(maximum,maximum),(1,0),(0,maximum)}
            if n:
                intervals.add((n-1,n))
                if count < maximum: intervals.add((1,1+count))
            for cap,interval in product(sorted({n,n+2}),sorted(intervals)):
                first,stop=interval
                flag=2 if lo>m or count>m-lo else int(first<=stop<=n and stop-first==count)
                final=dst[:first]+src_bits[lo:lo+count]+dst[stop:] if flag==1 else dst
                code=(n<<2)|flag;counts[flag]+=1
                args=(n,cap,m,lo,count,first,stop)
                cases.append((*args,*dst,*src_bits));oracle.append((code,*final,*src_bits))
                if len(cases)%47==1:
                    image=packed(final)+bytes([255])*((cap-n)*8)+packed(src_bits)
                    references.append((*args,code,*packed(dst+src_bits),*image))
    inputs=tape(cases);expected=tape(oracle)
    (path/'cases.tsv').write_text(inputs)
    for exe,argv in [('release',[path/'release']),('fatal',[path/'fatal']),('Rust',[out/'stock',kind])]:
        actual=run(argv,inputs)
        (path/(exe+'.tsv')).write_text(actual)
        assert actual==expected,(kind,exe)
    refs=path/'reference.tsv';refs.write_text(tape(references))
    reference=run(['lean','--run',here/'CopyFrom.lean',src,refs]).strip()
    summary[kind]=dict(cases=len(cases),refused=counts[0],copied=counts[1],invalid_source=counts[2],reference=reference,frontend=checked)

def reject(name,source,reason):
    path=out/(name+'.vive');path.write_text('import storage\n'+source+'\n')
    for mode,argv in [('check',[bins/'vive','check',path]),('export',[bins/'nativeC','export',path,'bad','bad_copy'])]:
        p=subprocess.run(argv,text=True,capture_output=True)
        assert p.returncode==1 and reason in p.stderr,(name,mode,p.stderr)
        summary.setdefault('rejected',{})[name+'/'+mode]=p.stderr.strip()

for item,source,reason in [('owner','owner','scalar elements'),('f32','word','same scalar type')]:
    reject(item,'proc bad in dst:buffer<'+item+'> src:slice<'+source+'> ok = err =\n  buffer.copy_from_slice dst 0 0 src ?\n  return ok\nend',reason)
aliased='''proc bad in dst:buffer<word> ok = err =
  locals root:ref<buffer<word>> src:slice<word>
  ref.local root dst
  slice.open src root 0 0 else close
  buffer.copy_from_slice dst 0 0 src else failed
  drop src
  drop root
  return ok
failed:
  drop src
close:
  drop root
  return err
end'''
reject('borrowed-destination',aliased,'live read span or reference')
helper='''proc apply in dst:buffer<word> src:slice<word> ok = err =
  buffer.copy_from_slice dst 0 0 src ?
  return ok
end
'''
reject('borrowed-call',helper+aliased.replace('buffer.copy_from_slice dst 0 0 src','call apply dst src'),
       'live read span or reference')
summary.update(source=run(['git','-C',here,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),rust=version)
(out/'qualification.json').write_text(json.dumps(summary,indent=2)+'\n')
print({k:v for k,v in summary.items() if k in patterns})
