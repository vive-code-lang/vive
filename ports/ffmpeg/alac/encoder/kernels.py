"""Compare encoder bitstreams and adaptive prediction with FFmpeg and page-protected planes."""
import argparse,ctypes as C,json,mmap,random,struct,subprocess,sys
from pathlib import Path
from contextlib import contextmanager
HERE=Path(__file__).resolve().parent;PORT=HERE.parents[1];sys.path.insert(0,str(PORT))
from upstream.avclient import client_link

@contextmanager
def guarded(data):
    pages=max(1,(len(data)+mmap.PAGESIZE-1)//mmap.PAGESIZE);n=pages*mmap.PAGESIZE
    with mmap.mmap(-1,n+mmap.PAGESIZE) as memory:
        base=C.addressof(C.c_char.from_buffer(memory));assert C.CDLL(None).mprotect(C.c_void_p(base+n),C.c_size_t(mmap.PAGESIZE),0)==0
        addr=base+n-len(data)
        if data:C.memmove(addr,data,len(data))
        yield addr
def grade(a):
    dest=a.work;dest.mkdir(parents=True,exist_ok=True);ff=a.build/'stock';cc=a.cc;core=a.core;d=HERE
    native=dest/'native.so';checked=dest/'checked.so'
    cmd=client_link(ff);i=cmd.index('ffprobe_g');cmd[i:i+1]=[native,'-std=c11','-DHAVE_AV_CONFIG_H','-fPIC','-shared','-I',ff,'-I',(ff/'src').resolve(),d/'oracle.c'];subprocess.run(cmd,cwd=ff,check=True)
    units={'header':['alac_element_header','alac_encode_cookie','alac_packet_capacity','alac_encode_profile','alac_end_packet'],'samples':['alac_stereo_mode','alac_prepare_samples','alac_verbatim_samples','alac_write_low'],'entropy':['alac_encode_residuals'],'predict':['alac_fixed_coefficients','alac_write_coefficients','alac_encode_predict']};cs=[]
    for module,names in units.items():
     for name in names:
      out=dest/(name+'.c');cs.append(out)
      with out.open('w') as f:subprocess.run([core/'.lake/build/bin/nativeC','export',d/(module+'.vive'),name,'vive_'+name],stdout=f,check=True)
    flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if a.sanitize else []
    subprocess.run([cc,'-std=c11','-O3','-fPIC','-shared','-I',core/'runtime',*flags,*cs,'-o',checked],check=True);v=C.CDLL(str(checked));n=C.CDLL(str(native));p=C.c_void_p;w=C.c_uint64;z=C.c_size_t;i=C.c_int;ow=C.POINTER(w);oi=C.POINTER(i)
    def bind(fn,ret,*args):fn.argtypes=list(args);fn.restype=ret;return fn
    ve=bind(v.vive_alac_encode_residuals,C.c_bool,p,z,p,z,w,w,w,ow);ne=bind(n.native_entropy,i,p,i,p,i,i,i)
    vp=bind(v.vive_alac_encode_predict,C.c_bool,p,z,p,z,p,z,p,z,w,w,w,w);np=bind(n.native_predict,None,p,p,i,i,p,i,i)
    vs=bind(v.vive_alac_stereo_mode,C.c_bool,p,z,p,z,w,ow,ow);ns=bind(n.native_stereo,None,p,p,i,oi,oi)
    head=bind(v.vive_alac_element_header,C.c_bool,p,z,w,w,w,w,w,w,ow);vb=bind(v.vive_alac_verbatim_samples,C.c_bool,p,z,p,z,p,z,w,w,w,w,w,ow);nv=bind(n.native_verbatim,i,p,i,p,p,i,i,i,i)
    counts=dict(entropy=0,predict=0,stereo=0,raw=0,truncated=0);rng=random.Random(1277)
    for count in (1,2,3,5,7,13,29,33,127,1024,4096):
     for key in range(6):
      src=[0 if key==0 else (v%7)*(1 if v%3 else -1) if key==1 else rng.randrange(-120,120) if key==2 else (0 if rng.randrange(8) else rng.choice((-32768,32767))) if key==3 else rng.randrange(-32768,32768) for v in range(count)]
      data=struct.pack('<'+'i'*count,*src);size=count*8+64
      for width in (1,8,16,17,24,25):
       # Predictor residuals are already sign-extended to this width.
       mask=(1<<width)-1;clamped=[(((s&mask)^(1<<(width-1)))-(1<<(width-1))) for s in src];pcm=struct.pack('<'+'i'*count,*clamped);native_src=C.create_string_buffer(pcm)
       for start in (0,3,7):
        out=C.create_string_buffer(size);expected=ne(out,size,native_src,count,width,start)
        with guarded(pcm) as inp,guarded(bytes(size)) as dst:
         at=w(717);assert ve(dst,size,inp,len(pcm),start,count,width,C.byref(at)),(count,key,width,start);assert at.value==expected and C.string_at(dst,(expected+7)//8)==out.raw[:(expected+7)//8],(count,key,width,start,at.value,expected);counts['entropy']+=1
        if expected>8:
         short=(expected-1)//8
         with guarded(pcm) as inp,guarded(bytes(short)) as dst:
          assert not ve(dst,short,inp,len(pcm),start,count,width,C.byref(w()));counts['truncated']+=1
      for order in (0,1,4,6,8,16,30):
       for quant in (1,6,9):
        co=struct.pack('<'+'i'*order,*[rng.randrange(-180,180) for _ in range(order)]);native_co=C.create_string_buffer(co);out=C.create_string_buffer(b'\xa5'*(count*4));np(C.create_string_buffer(data),out,count,17,native_co,order,quant)
        with guarded(data) as inp,guarded(co) as coefs,guarded(bytes(len(co))) as work,guarded(b'\xa5'*(count*4)) as dst:
         assert vp(inp,len(data),dst,len(data),coefs,len(co),work,len(co),count,17,order,quant) and C.string_at(dst,len(data))==out.raw[:len(data)],(count,key,order,quant);counts['predict']+=1
      for kind in range(4):
       other=[v if kind==0 else -v if kind==1 else 0 if kind==2 else rng.randrange(-32768,32768) for v in src];od=struct.pack('<'+'i'*count,*other);ls=C.create_string_buffer(data);rs=C.create_string_buffer(od);sh=i();wt=i();ns(ls,rs,count,C.byref(sh),C.byref(wt))
       with guarded(data) as l,guarded(od) as r:
        a=w();b=w();assert vs(l,len(data),r,len(od),count,C.byref(a),C.byref(b));assert (a.value,b.value,C.string_at(l,len(data)),C.string_at(r,len(od)))==(sh.value,wt.value,ls.raw[:len(data)],rs.raw[:len(od)]),(count,key,kind,src[:10],other[:10],(a.value,b.value),(sh.value,wt.value),C.string_at(l,min(len(data),24)).hex(),ls.raw[:min(len(data),24)].hex(),C.string_at(r,min(len(od),24)).hex(),rs.raw[:min(len(od),24)].hex());counts['stereo']+=1
      for depth in (16,24):
       unit=2 if depth==16 else 4;fmt='h' if unit==2 else 'i';a=b''.join(struct.pack('<'+fmt,v if depth==16 else v<<8) for v in src);b=b''.join(struct.pack('<'+fmt,(-v-1) if depth==16 else (-v-1)<<8) for v in src)
       for ch in (1,2):
        for start in (0,3,7):
         size=2*count*unit+64;out=C.create_string_buffer(size);expected=nv(out,size,C.create_string_buffer(a),C.create_string_buffer(b),count,depth,ch,start)
         with guarded(bytes(size)) as dst,guarded(a) as l,guarded(b) as r:
          pos=w(start);end=w();assert head(dst,size,start,ch-1,0,count,0,1,C.byref(pos)) and vb(dst,size,l,len(a),r,len(b),pos.value,count,ch,depth,0,C.byref(end))
          assert end.value==expected and C.string_at(dst,(expected+7)//8)==out.raw[:(expected+7)//8],(count,key,depth,ch,start,pos.value,end.value,expected);counts['raw']+=1
    return counts

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('work','build','core','report'):p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--cc',default='gcc');p.add_argument('--sanitize',action='store_true');a=p.parse_args()
    result=grade(a);a.report.write_text(json.dumps(result,indent=2)+'\n');print(result)
