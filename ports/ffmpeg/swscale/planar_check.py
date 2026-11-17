"""Compare the public planar conversions with pinned libswscale AVFrames."""
import argparse
import ctypes as ct
import json
import os
import platform
import random
import shlex
import subprocess
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(HERE.parent),str(HERE.parent/'upstream')]
from pipe_test import pipe_output
from check import CACHE

NATIVE_C=HERE.parents[2]/'core/.lake/build/bin/nativeC'

WORD=ct.c_uint64
BYTE=ct.c_ubyte
PTR=ct.POINTER(BYTE)
DIMS=[(16,12),(24,18),(31,18),(32,18),(17,13),(31,17),(18,13),(30,18),(9,9),(5,4),
      (3,3),(1,1),(4,3),(12,7),(19,12),(17,11),(1,8),(17,1),(34,21),(127,97)]
YUV=('yuv420p','yuv422p','yuv444p')
RGB=('rgb24','bgr24','rgb0','bgr0','rgba','bgra')

PROFILE_NAMES=('portable','native_aarch64','native_x86_ssse3','native_x86_mmxext')


def build(compiler,stock,work,sanitize=False):
    sources=[]
    for name,src in [('sws_planar_rgb','planar.vive'),('sws_rgb_planar','planar_inverse.vive')]:
        file=work/(name+'.c');sources.append(file)
        with file.open('wb') as f:
            subprocess.run([compiler,'export',HERE/src,name,'vive_'+name],stdout=f,check=True)
    hooks=work/'planar-hooks.h'
    hooks.write_text('#include <stddef.h>\nvoid *planar_calloc(size_t,size_t);\nvoid planar_free(void *);\n'
                     '#define VV_CALLOC planar_calloc\n#define VV_FREE planar_free\n')
    opts=['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer',
          '-DPLANAR_SANITIZE','-include',hooks] if sanitize else ['-O3','-shared','-fPIC']
    output=work/('planar-sanitize' if sanitize else 'planar.so')
    config=dict(line.split('=',1) for line in (stock/'ffbuild/config.mak').read_text().splitlines() if '=' in line)
    libs=('swscale','avutil')
    command=[*shlex.split(os.environ.get('CC',config['CC'])),'-std=c11',*opts,'-I',HERE,'-I',compiler.parents[3]/'runtime',
             '-I',stock,'-I',(stock/'src').resolve(),HERE/'planar_frame.c',*sources]
    command.extend(stock/('lib'+lib)/('lib'+lib+'.a') for lib in libs)
    for lib in libs:command.extend(shlex.split(config['EXTRALIBS-'+lib]))
    subprocess.run([*command,'-o',output],cwd=stock,check=True)
    return output


def load(binary):
    lib=ct.CDLL(str(binary))
    fields=[x for _ in range(4) for x in (PTR,ct.c_size_t)]+[WORD]*12
    for name,results in [('vive_sws_planar_rgb',1),('vive_sws_rgb_planar',3)]:
        f=getattr(lib,name);f.argtypes=fields+[ct.POINTER(WORD)]*results;f.restype=ct.c_bool
    lib.planar_open.argtypes=[ct.c_int]*10+[ct.c_char_p,BYTE,ct.c_uint];lib.planar_open.restype=ct.c_void_p
    lib.planar_run.argtypes=[ct.c_void_p,ct.c_int,ct.c_void_p];lib.planar_run.restype=ct.c_int
    lib.planar_measure.argtypes=[ct.c_void_p,ct.c_int,ct.c_int];lib.planar_measure.restype=WORD
    lib.planar_close.argtypes=[ct.c_void_p];lib.planar_close.restype=None
    lib.planar_policy.argtypes=[ct.c_int];lib.planar_policy.restype=None
    lib.planar_native_arithmetic.argtypes=[];lib.planar_native_arithmetic.restype=ct.c_int
    return lib


def shape(w,h,sub,layout):
    cw=w if sub==2 else (w+1)//2;ch=(h+1)//2 if sub==0 else h
    return [(w,h),(cw,ch),(cw,ch),(w*(3 if layout<2 else 4),h)]


class Plane:
    def __init__(self,raw,width,height,pad,backwards,fill):
        self.width,self.height=width,height
        self.stride=(width+pad)*(-1 if backwards else 1)
        self.size=abs(self.stride)*(height-1)+width
        self.data=(BYTE*(self.size+13))(*([fill]*(self.size+13)))
        self.ptr=ct.cast(ct.byref(self.data,5),PTR)
        if raw is not None:
            for j in range(height):
                i=self.offset(j);self.data[i:i+width]=raw[j*width:(j+1)*width]
        self.before=bytes(self.data)

    def offset(self,j):return 5+(j if self.stride>0 else self.height-1-j)*abs(self.stride)

    def check(self,want):
        expected=bytearray(self.before)
        for j in range(self.height):
            off=self.offset(j);expected[off:off+self.width]=want[j*self.width:(j+1)*self.width]
        if bytes(self.data)!=expected:
            i=next(i for i,(x,y) in enumerate(zip(self.data,expected)) if x!=y)
            raise AssertionError(('physical byte',i,self.data[i],expected[i]))


def native(lib,dims,settings,raw,direction,signs,fill,pattern=17,arm=0):
    sub,layout,matrix,rng,loc,arithmetic=settings;w,h=dims
    ds=shape(w,h,sub,layout)
    length=sum(p*q for p,q in ds[:3]) if direction else ds[3][0]*h
    result=(BYTE*length)()
    trial=lib.planar_open(w,h,sub,layout,rng,matrix,loc,arithmetic,direction,signs,raw,fill,pattern)
    if not trial:raise RuntimeError(('frame allocation',dims,settings))
    try:assert lib.planar_run(trial,arm,result),(dims,settings,direction,signs)
    finally:lib.planar_close(trial)
    return bytes(result)


def guard_subcase(dims,settings,direction):
    w,h=dims;sub,layout,_,rng,_,arithmetic=settings
    return bool(direction and sub==0 and layout==1 and rng!=2 and arithmetic==1 and w>=16 and not w%2 and h%2)


def sample(dims,settings,direction):
    w,h=dims;sub,layout,_,_,_,_=settings
    ds=shape(w,h,sub,layout)
    n=w*h*(3 if layout<2 else 4) if direction else sum(x*y for x,y in ds[:3])
    return random.Random(w*7919+h*17+sub*131+layout).randbytes(n)


def guarded(lib,dims,settings,direction,signs,raw=None,fill=211):
    w,h=dims;sub,layout,matrix,rng,loc,arithmetic=settings
    ds=shape(w,h,sub,layout); raw=sample(dims,settings,direction) if raw is None else raw
    planes=[];offset=0
    for k,(width,height) in enumerate(ds):
        source=(k==3)==bool(direction);n=width*height
        planes.append(Plane(raw[offset:offset+n] if source else None,width,height,k+3,(signs>>k)&1,fill))
        if source:offset+=n
    order=(3,0,1,2) if direction else (0,1,2,3)
    args=[value for k in order for value in (planes[k].ptr,planes[k].size)]
    args.extend([*settings,w,h,*[planes[k].stride for k in order]])
    f=lib.vive_sws_rgb_planar if direction else lib.vive_sws_planar_rgb
    result=[WORD(71+k) for k in range(3 if direction else 1)]
    ok=f(*args,*[ct.byref(r) for r in result])
    if guard_subcase(dims,settings,direction):
        assert not ok and all(bytes(p.data)==p.before for p in planes) and all(r.value==71+k for k,r in enumerate(result))
        return None
    destinations=(0,1,2) if direction else (3,)
    assert ok and [r.value for r in result]==[planes[k].size for k in destinations],(dims,settings,direction,signs)
    expected=native(lib,dims,settings,raw,direction,signs,fill)
    offset=0
    for k,p in enumerate(planes):
        if k in destinations:
            n=p.width*p.height;p.check(expected[offset:offset+n]);offset+=n
        else:assert bytes(p.data)==p.before
    return expected


def refusals(lib):
    params=[0,2,2,1,0,1,16,12,16,8,8,64]
    data=[(BYTE*4096)(*([91]*4096)) for _ in range(4)]
    results=[]
    for inverse in (0,1):
        fn=lib.vive_sws_rgb_planar if inverse else lib.vive_sws_planar_rgb
        for name in ['range','matrix','location','arithmetic','format','zero','size','short_view','negative_stride',
                     'short_stride','overlap','result_overlap']+(['outputs_alias','result_alias'] if inverse else []):
            config=params[:]; views=[v for p in data for v in (p,4096)]
            config[8:]=[64,16,8,8] if inverse else [16,8,8,64]
            words=[WORD(100+j) for j in range(3 if inverse else 1)];sinks=[ct.byref(v) for v in words]
            changes={'range':(3,3),'matrix':(2,8),'location':(4,7),'arithmetic':(5,4),'format':(1,6),
                     'zero':(7,0),'size':(6,2147483647),'negative_stride':(8,1<<63),'short_stride':(9,1)}
            if name in changes:k,x=changes[name];config[k]=x
            if name=='short_view':views[5]=1
            if name=='overlap':views[6]=views[0]
            if name=='outputs_alias':views[6]=views[2]
            if name=='result_overlap':sinks[0]=ct.cast(data[-1],ct.POINTER(WORD))
            if name=='result_alias':sinks[1]=sinks[0]
            assert not fn(*views,*config,*sinks) and [v.value for v in words]==[100+j for j in range(len(words))],(inverse,name)
            assert all(bytes(a)==bytes([91])*4096 for a in data),(inverse,name)
            results.append(('rgb_to_yuv' if inverse else 'yuv_to_rgb')+':'+name)
    return results


def whole_cli(lib,ff,arithmetic):
    matrices={1:'bt709',2:'bt601',9:'bt2020'}
    locations=('unspecified','left','center','topleft','top','bottomleft','bottom')
    cells=[(0,2,1,2,2,16,12),(0,0,2,1,1,17,13),(1,1,1,9,3,22,9),(2,5,2,1,2,15,11)]
    results=[]
    for sub,packed,rng,matrix,loc,w,h in cells:
        config=(sub,packed,matrix,rng,loc,arithmetic);cm=matrices[matrix];color_range='pc' if rng==2 else 'tv'
        for inverse in (0,1):
            source=sample((w,h),config,inverse)
            src,dst=(RGB[packed],YUV[sub]) if inverse else (YUV[sub],RGB[packed])
            filter=(f'scale=iw:ih:in_color_matrix={cm}:out_color_matrix={cm}'
                    f':in_range={"pc" if inverse else color_range}:out_range={color_range if inverse else "pc"}'
                    f':{"out" if inverse else "in"}_chroma_loc={locations[loc]}')
            args=[ff,'-nostdin','-v','error','-filter_threads','1']
            if arithmetic==0:args+=['-cpuflags','0']
            elif arithmetic==3:args+=['-cpuflags','mmx+mmxext+cmov+sse+sse2']
            args+=['-f','rawvideo','-pixel_format',src,'-video_size',f'{w}x{h}','-i','pipe:0','-vf',filter,
                   '-frames:v','1','-threads:v','1','-pix_fmt',dst,'-f','rawvideo','pipe:1']
            expected=guarded(lib,(w,h),config,inverse,0,source,0)
            observed=pipe_output(args,source)
            assert observed==expected,(src,dst,w,h,cm,rng,loc)
            results.append({'source':src,'destination':dst,'geometry':[w,h],
                            'matrix':cm,'range':rng,'chroma_location':loc,'arithmetic':arithmetic,'bytes':len(observed)})
    return results


def player(lib,root,arithmetic):
    results={}
    for name in ('color','rational-rate','odd-full-range','tagged','wide-aspect'):
        head,body=(root/(name+'.y4m')).read_bytes().split(b'\n',1)
        fields={s[:1]:s[1:] for s in head.split()[1:]};w,h=int(fields[b'W']),int(fields[b'H'])
        size=sum(x*y for x,y in shape(w,h,0,2)[:3]);rgb=bytearray();frames=0
        while body:
            marker,body=body.split(b'\n',1);assert marker.startswith(b'FRAME')
            pic,body=body[:size],body[size:]
            got=guarded(lib,(w,h),(0,2,2,2 if b'XCOLORRANGE=FULL' in head else 0,0,arithmetic),0,0,pic,0)
            rgb.extend(value for i,value in enumerate(got) if i%4!=3);frames+=1
        assert rgb==(root/(name+'-stock-file.rgb')).read_bytes(),name
        results[name]={'frames':frames,'uploaded_rgb_bytes':len(rgb)}
    return results


def qualify_profile(binary,stock,fixtures,policy):
    lib=load(binary)
    counts=Counter();refused=Counter();padding=[];commands=[];captured={}
    native_mode=lib.planar_native_arithmetic()
    lib.planar_policy(policy)
    for i,dims in enumerate(DIMS):
        for sub in range(3):
            for layout in range(6):
                for rng in range(3):
                    for loc in range(7):
                        matrix=(2,1,6,5,9)[(i+loc+rng+layout)%5]
                        config=(sub,layout,matrix,rng,loc,policy)
                        signs=(i*7+layout*5+loc+rng)%16
                        for direction in (0,1):
                            try:output=guarded(lib,dims,config,direction,signs)
                            except AssertionError as error:raise AssertionError((dims,config,direction,signs,error)) from error
                            label=PROFILE_NAMES[policy]+('/rgb_to_yuv' if direction else '/yuv_to_rgb')
                            if output is None:refused[label]+=1
                            else:counts[label]+=1
    for dims in ((8193,2),(8194,3),(2,8193),(11001,5)):
        assert guarded(lib,dims,(0,2,2,1,0,policy),0,0) is not None
    commands.extend(whole_cli(lib,stock/'ffmpeg',policy))
    if policy and fixtures and policy==native_mode:captured=player(lib,fixtures,policy)
    if policy==1:
        for dims in ((32,17),(34,21),(32,18)):
            config=(0,1,2,1,0,policy);raw=sample(dims,config,1)
            a=native(lib,dims,config,raw,1,0,211,0);b=native(lib,dims,config,raw,1,0,211,77)
            for pattern,expected in [(0,a),(77,b)]:
                assert native(lib,dims,config,raw,1,0,211,pattern,arm=3)==expected
            differences=sum(x!=y for x,y in zip(a,b));assert bool(differences)==bool(dims[1]%2)
            padding.append({'geometry':dims,'changed_active_bytes':differences,'matched_source_padding_patterns':2})
    return counts,refused,padding,commands,captured


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c',type=Path,default=NATIVE_C)
    p.add_argument('--stock-build',type=Path,default=CACHE/'vive-media-img2dec-close-builtin/stock')
    p.add_argument('--player-fixtures',type=Path)
    p.add_argument('--sanitize',action='store_true')
    p.add_argument('--report',type=Path,required=True)
    args=p.parse_args();cc,stock=args.native_c.resolve(),args.stock_build.resolve()
    counts=Counter();refused=Counter();asans=[];captured={};padding=[];commands=[]
    with TemporaryDirectory(prefix='vive-planar-') as tmp:
        work=Path(tmp);binary=build(cc,stock,work);lib=load(binary)
        native=lib.planar_native_arithmetic()
        policies=(0,3,2) if native==2 else (0,native) if native else (0,)
        # FFmpeg initializes rgb2rgb dispatch once per process. Give each CPU
        # policy a fresh library process before the first sws_scale_frame.
        for policy in policies:
            with ProcessPoolExecutor(max_workers=1,mp_context=get_context('spawn')) as pool:
                pc,pr,pp,pm,pf=pool.submit(qualify_profile,binary,stock,args.player_fixtures,policy).result()
            counts.update(pc);refused.update(pr);padding.extend(pp);commands.extend(pm);captured.update(pf)
        negatives=refusals(lib)
        if args.sanitize:
            exe=build(cc,stock,work,True)
            for policy in policies:
                for dims in [(16,12),(17,13),(31,18)]:
                    w,h=dims
                    for sub in range(3):
                        for layout in (0,1,2,5):
                            for direction in (0,1):
                                rng=2 if w==17 else 1;loc=3 if w==17 else 0
                                cfg=(sub,layout,2,rng,loc,policy)
                                if guard_subcase(dims,cfg,direction):continue
                                signs=(sub*3+w+direction)%16
                                proc=subprocess.run([exe,*map(str,(w,h,sub,layout,rng,direction,signs,policy,loc))],capture_output=True,text=True)
                                if proc.returncode:raise AssertionError((dims,cfg,direction,signs,proc.stderr))
                                asans.append(int(proc.stdout))
    report={'compiler_archive':cc.parents[4].name,'stock':subprocess.check_output([stock/'ffmpeg','-version'],text=True).splitlines()[0],
            'machine':platform.machine(),'geometries':DIMS,'formats':[YUV,RGB],'matrices':[2,5,6,1,9],
            'ranges':[0,1,2],'locations':list(range(7)),'arithmetic_profiles':policies,
            'matched_guarded_frames':dict(counts),'stock_reads_beyond_active_image':dict(refused),'refusals':negatives,
            'long_narrow_checks_per_policy':4,'stock_padding_experiment':padding,'actual_ffmpeg_commands':commands,'ffplay_uploads':captured,
            'asan_ubsan_frames':len(asans),'allocation_refusals':sum(asans)}
    args.report.write_text(json.dumps(report,indent=2)+'\n')
    print(sum(counts.values()),'stock frames match; sanitizer frames',len(asans),'; allocation refusals',sum(asans))


if __name__=='__main__':main()
