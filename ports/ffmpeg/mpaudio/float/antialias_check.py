"""Compare fixed-target float antialias through Values, typed IEEE regions and pinned FFmpeg."""
import argparse
from collections import Counter
import ctypes as C
from contextlib import nullcontext
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
MPA=HERE.parent
ROOT=MPA.parents[2]
IEEE=ROOT/'core/design/ieee'
sys.path.insert(0,str(MPA))
sys.path.insert(0,str(MPA.parent))
from reference import CACHE, REVISION
from scalefactors_check import intensity_fixture
from spectral_check import between
from spectral_registered_check import make_command

NAMES=('mp3_aa_arm_low','mp3_aa_arm_high','mp3_aa_split_low','mp3_aa_split_high')
DIRECT=('mp3_antialias_float','vive_mp3_antialias_float')
EXTERNAL=('l3-he_mode.bit','l3-test45.bit','l3-test46.bit')
U=C.c_uint64
P=C.c_void_p


def oracle(src):
    floating=(src/'mpegaudiodec_float.c').read_text()
    template=(src/'mpegaudiodec_template.c').read_text()
    return '\n'.join(['''
#include <stdint.h>
#include <string.h>
#define SBLIMIT 32
#define USE_FLOATS 1
#define INTFLOAT float
typedef struct { int unused; } MPADecodeContext;
typedef struct { int block_type,switch_point; float sb_hybrid[576]; } GranuleDef;
''', between(floating,'static const float csa_table','#include "mpegaudiodec_template.c"'),
        between(template,'#ifndef compute_antialias','static void compute_imdct'), '''
void REF_NAME(uint32_t *bits,unsigned block,unsigned mixed) {
    GranuleDef g={.block_type=block,.switch_point=mixed};
    memcpy(g.sb_hybrid,bits,sizeof g.sb_hybrid);
    compute_antialias(0,&g);
    memcpy(bits,g.sb_hybrid,sizeof g.sb_hybrid);
}
#ifdef EXPOSE_COEFFICIENTS
void ref_coeff(unsigned j,uint32_t *cs,uint32_t *ca) {
    memcpy(cs,&csa_table[j][0],4); memcpy(ca,&csa_table[j][1],4);
}
#endif
'''])


def generate(a,tmp):
    region=[a.lean.resolve(),'--run',IEEE/'Region.lean']
    env=os.environ|{'LEAN_PATH':os.pathsep.join(str(p.resolve()) for p in (a.region_lib,a.core_lib))}
    source=HERE/'antialias_regions.vive'
    names=subprocess.check_output([*region,'check',source],env=env,text=True).splitlines()
    assert tuple(names)==NAMES
    with (tmp/'regions.c').open('wb') as out:
        subprocess.run([*region,'emit',source],env=env,stdout=out,check=True)
    values=HERE/'antialias.vive'
    with (tmp/'values.c').open('wb') as out:
        subprocess.run([a.native_c.resolve(),'export',values,*DIRECT,'--trust-foreign-module',values],stdout=out,check=True)
    (tmp/'original.c').write_text(oracle(a.upstream/'libavcodec'))
    return [*region,'run',source],env


def objects(a,tmp,sanitize):
    san=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer'] if sanitize else []
    flags=[a.cc,'-std=c11','-O2','-fPIC',*san]
    def compile(name,source,extra=()):
        obj=tmp/(name+'.o')
        subprocess.run([*flags,*extra,'-c',source,'-o',obj],check=True)
        return obj
    aliases=[f'-Dvive_scalar_{i}={name}' for i,name in enumerate(NAMES)]
    region=compile('regions',tmp/'regions.c',[*aliases,'-I',IEEE,'-frounding-math','-ffp-contract=off','-fno-fast-math'])
    def stage(label,proc,pair):
        return compile(label,tmp/'values.c',['-I',a.runtime,'-Dvive_mp3_antialias_float='+proc,'-Dvive_mp3_aa_pair='+pair])
    arm=stage('arm',DIRECT[1],'vive_mp3_aa_pair')
    bridge=compile('bridge',HERE/'antialias_bridge.c')
    split=stage('split','split_antialias','split_pair')
    split_bridge=compile('split-bridge',HERE/'antialias_bridge.c',['-Dvive_mp3_aa_pair=split_pair',
                  '-Dmp3_aa_arm_low=mp3_aa_split_low','-Dmp3_aa_arm_high=mp3_aa_split_high'])
    fault=stage('fault','fault_antialias','fault_pair')
    upstream=['-O3','-fno-signed-zeros','-fno-math-errno']
    original=compile('ref-arm',tmp/'original.c',[*upstream,'-DREF_NAME=ref_arm','-DEXPOSE_COEFFICIENTS'])
    separate=compile('ref-split',tmp/'original.c',[*upstream,'-ffp-contract=off','-DREF_NAME=ref_split'])
    return [region,arm,bridge], [split,split_bridge,original,separate], fault, flags


def quiet(x):
    return (x&0x7fc00000)==0x7fc00000


def reference_rows(lib,run,env):
    buffer=C.c_uint32*576
    lib.ref_coeff.argtypes=[C.c_uint,C.POINTER(C.c_uint32),C.POINTER(C.c_uint32)]; lib.ref_coeff.restype=None
    for fn in (lib.ref_arm,lib.ref_split):
        fn.argtypes=[P,C.c_uint,C.c_uint]; fn.restype=None
    special=[0,0x80000000,1,0x7fffff,0x00800000,0x7f7fffff,0x7f800000,0xff800000,0x7fc055aa,0x7f800001]
    inputs=[(0x3f421738,0x3fc6747a),(0xc3c58000,0x42095e6e)]+[(x,y) for x in special for y in special]
    rows=[]; expect=[]
    for j in range(8):
        cs,ca=C.c_uint32(),C.c_uint32()
        lib.ref_coeff(j,C.byref(cs),C.byref(ca))
        for x,y in inputs:
            for i,name in enumerate(NAMES):
                plane=buffer()
                plane[17-j]=x; plane[18+j]=y
                (lib.ref_arm if i<2 else lib.ref_split)(plane,2,1)
                expect.append(plane[17-j if i%2==0 else 18+j])
                rows.append(f'{name} {x} {y} {cs.value} {ca.value}')
    for name in NAMES:
        expect.append(None); rows.append(f'{name} 4294967296 0 0 0')
    values=subprocess.check_output(run,input='\n'.join(rows)+'\n',text=True,env=env).splitlines()
    nan_diffs=0
    for row,actual,want in zip(rows,values,expect,strict=True):
        if want is None: assert actual=='refused',row
        elif int(actual)!=want:
            assert quiet(int(actual)) and quiet(want),(row,actual,want)
            nan_diffs+=1
    return {'original_scalar_words':len(expect)-4,'width_refusals':4,'arithmetic_nan_payload_differences':nan_diffs}


def captured(lib,folder):
    stage=lib.vive_mp3_antialias_float
    stage.argtypes=[P,C.c_size_t,P,C.c_size_t,U,U,U,C.POINTER(U)]; stage.restype=C.c_bool
    scratch=C.create_string_buffer(1984)
    records=[]
    for index in sorted(folder.glob('*.jsonl')):
        spectrum=index.with_suffix('.f32le')
        if not spectrum.is_file(): continue
        result=Counter(); name=None
        with spectrum.open('rb') as data,index.open() as meta:
            pre={}
            for line in meta:
                row=json.loads(line)
                if row['stage'] not in ('post_reorder','post_antialias'): continue
                key=(row['packet'],row['offset'],row['gr'],row['ch'])
                data.seek(row['spectral_byte']); payload=data.read(2304); assert len(payload)==2304
                if row['stage']=='post_reorder':
                    assert key not in pre; pre[key]=payload; continue
                source=C.create_string_buffer(pre.pop(key)); count=U(999)
                assert stage(source,2304,scratch,1984,row['block'],row['mixed'],0,C.byref(count))
                assert bytes(source.raw[:2304])==payload,(index.name,key)
                result['granules']+=1; result['boundaries']+=count.value
                result['mixed']+=row['block']==2 and bool(row['mixed']); name=row['input']
            assert not pre and name
        records.append({'input':name,**result})
    assert records
    return records


SHADOW='''
#if USE_FLOATS
            {
                uint8_t source[sizeof(g->sb_hybrid)], scratch[1984];
                uint64_t boundaries=UINT64_MAX;
                int inject=!injected && getenv("VIVE_AA_FORCE_FALLBACK") && (g->block_type!=2 || g->switch_point);
                int previous=FE_TONEAREST;
                memcpy(source,g->sb_hybrid,sizeof source);
                if (inject) {
                    previous=fegetround();
                    if (fesetround(FE_UPWARD)) abort();
                    injected=1;
                }
                int accepted=vive_mp3_antialias_float(source,sizeof source,scratch,sizeof scratch,
                                                      g->block_type,g->switch_point,HAVE_BIGENDIAN,&boundaries);
                if (inject && fesetround(previous)) abort();
                if (!accepted) {
                    if (!inject || boundaries!=UINT64_MAX || memcmp(source,g->sb_hybrid,sizeof source)) abort();
                    compute_antialias(s,g);
                    fprintf(stderr,"VIVE_FLOAT_AA_FALLBACK\\n");
                } else {
                    compute_antialias(s,g);
                    if (inject || memcmp(source,g->sb_hybrid,sizeof source)) abort();
                    memcpy(g->sb_hybrid,source,sizeof source);
                    fprintf(stderr,"VIVE_FLOAT_AA %d %d %lld\\n",g->block_type,g->switch_point,(long long)boundaries);
                }
            }
#else
            compute_antialias(s,g);
#endif
'''


def registered(a,tmp,checked):
    build=a.registered_build.resolve(); src=(build/'src/libavcodec').resolve()
    template=(src/'mpegaudiodec_template.c').read_text()
    call='            compute_antialias(s, g);'
    assert template.count(call)==1
    decl='''#include <stdbool.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static _Thread_local int injected;
bool vive_mp3_antialias_float(uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t*);
'''
    patched=tmp/'template.c'; patched.write_text(decl+template.replace(call,SHADOW))
    stem='mpegaudiodec_float'; local=tmp/(stem+'.c'); obj=tmp/(stem+'.o')
    local.write_text((src/(stem+'.c')).read_text().replace('"mpegaudiodec_template.c"',f'"{patched}"'))
    target='libavcodec/'+stem+'.o'; original='src/'+target[:-1]+'c'
    command=make_command(build,target,'-B')
    command=[str(obj) if x==target else str(local) if x==original else str(obj.with_suffix('.d'))
             if x.endswith(stem+'.d') else x for x in command]
    assert command[command.index('-o')+1]==str(obj) and str(local) in command
    subprocess.run([command[0],'-I'+str(src),*command[1:]],cwd=build,check=True)
    exe=tmp/'ffmpeg-aa'
    link=make_command(build,'ffmpeg_g','-W','libavcodec/libavcodec.a')
    link[link.index('-o')+1]=str(exe)
    pos=link.index('-lavcodec'); link[pos:pos]=[str(obj),*map(str,checked)]
    subprocess.run(link,cwd=build,check=True)
    samples=a.samples.resolve(); authored=tmp/'intensity-8khz.mp3'; authored.write_bytes(intensity_fixture())
    files=sorted(samples.rglob('*.mp3'))+sorted((samples/'mp3-conformance').glob('*.bit'))
    assert files
    external=[a.conformance_vectors.resolve()/name for name in EXTERNAL] if a.conformance_vectors else []
    rows=[]
    for file in [*files,authored,*external]:
        args=['-v','error','-threads','1','-c:a','mp3float','-f','mp3','-i',file,'-f','f32le','pipe:1']
        actual=subprocess.run([exe,*args],capture_output=True,check=True)
        stock=subprocess.run([build/'ffmpeg',*args],capture_output=True,check=True)
        assert actual.stdout and actual.stdout==stock.stdout,file
        hits=Counter(tuple(map(int,s.split()[1:])) for s in actual.stderr.splitlines() if s.startswith(b'VIVE_FLOAT_AA '))
        assert hits,file
        name='minimp3/vectors/'+file.name if file in external else 'authored/'+file.name if file==authored else str(file.relative_to(samples))
        rows.append({'input':name,'granules':sum(hits.values()),'pcm_bytes':len(actual.stdout),
                     'boundaries':sum(k[2]*v for k,v in hits.items()),'mixed':sum(v for k,v in hits.items() if k[:2]==(2,1))})
    args=['-v','error','-threads','1','-c:a','mp3float','-f','mp3','-i',samples/'mp3-conformance/compl.bit','-f','f32le','pipe:1']
    fallback=subprocess.run([exe,*args],capture_output=True,check=True,env=os.environ|{'VIVE_AA_FORCE_FALLBACK':'1'})
    stock=subprocess.run([build/'ffmpeg',*args],capture_output=True,check=True)
    assert fallback.stdout==stock.stdout and fallback.stderr.splitlines().count(b'VIVE_FLOAT_AA_FALLBACK')==1
    return rows, {'file':'mp3-conformance/compl.bit','refused_active_granules':1,'stock_pcm_bytes':len(stock.stdout)}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',type=Path,required=True)
    p.add_argument('--region-lib',type=Path,required=True,help='Prebuilt Core IEEE region .olean directory.')
    p.add_argument('--core-lib',type=Path,required=True,help='Ordinary Core .olean directory used for the region build.')
    p.add_argument('--native-c',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    p.add_argument('--values-revision',help='Git revision of the supplied Values/nativeC compiler, when known.')
    p.add_argument('--runtime',type=Path)
    p.add_argument('--upstream',type=Path,default=CACHE/('FFmpeg-'+REVISION))
    p.add_argument('--registered-build',type=Path); p.add_argument('--samples',type=Path)
    p.add_argument('--conformance-vectors',type=Path)
    p.add_argument('--captured',type=Path,help='Original fixed-target mp3float pre/post float spectral-plane capture directory.')
    p.add_argument('--work',type=Path,help='Retain generated C, objects and private decoder in this scratch directory.')
    p.add_argument('--sanitize',action='store_true'); p.add_argument('--report',type=Path)
    p.add_argument('--cc',default=os.environ.get('CC','cc'))
    a=p.parse_args()
    if bool(a.registered_build)!=bool(a.samples) or (a.conformance_vectors and not a.registered_build):
        p.error('--registered-build and --samples go together; --conformance-vectors extends that pair')
    if platform.system()!='Darwin' or platform.machine()!='arm64': p.error('the measured target is Darwin arm64')
    a.runtime=(a.runtime or a.native_c.resolve().parents[3]/'runtime').resolve()
    if a.work: a.work.mkdir(parents=True,exist_ok=True)
    work=nullcontext(a.work.resolve()) if a.work else tempfile.TemporaryDirectory(prefix='vive-mp3-float-aa-')
    with work as folder:
        tmp=Path(folder); run,env=generate(a,tmp)
        report={'ffmpeg_revision':REVISION,'ieee_region_revision':'3d11f3dd',
                'target':subprocess.check_output([a.cc,'--version'],text=True).splitlines()[:2],
                'stock_object_observation':{'target':'arm64 Apple Clang 21, FFmpeg 8.1.1 stock mpegaudiodec_float.o',
                    'two_boundary_loop':'FMUL.2S at 0x5d78 and FMLA.2S at 0x5d80; second output at 0x5d84/0x5d8c',
                    'one_boundary_tail':'FMUL.4S at 0x5fac and FMLA.4S at 0x5fc0; second output at 0x5fd0/0x5fd8'},
                'boundary':'Values stages all active pairs. The typed region checks its calling thread before any arithmetic.',
                'source_arithmetic':'low=fma(x,cs,round32(y*(-ca))); high=fma(x,ca,round32(y*cs)).',
                'discriminator':{'coefficient_row':0,'input_hex':['3f421738','3fc6747a'],
                    'fused_output_hex':['3fb951e9','3f707d19'],'split_output_hex':['3fb951e8','3f707d18']},
                'original_discriminator':{'input':'mp3-conformance/compl.bit','offset':0,'granule':0,'channel':0,
                    'line':10,'input_hex':['c3c58000','42095e6e'],'fused_low_hex':'c3c56f64','split_low_hex':'c3c56f63'}}
        if a.values_revision: report['values_compiler_revision']=a.values_revision
        for sanitized in ([False,True] if a.sanitize else [False]):
            checked,controls,fault,flags=objects(a,tmp,sanitized)
            exe=tmp/'direct'
            subprocess.run([*flags,HERE/'antialias_probe.c',*checked,*controls,fault,'-lm','-o',exe],check=True)
            row=json.loads(subprocess.check_output([exe]))
            if sanitized:
                report['asan_ubsan']=row; assert row==report['release']
            else:
                report['release']=row
                shared=tmp/'regions-and-layout.so'
                subprocess.run([*flags,'-shared',*checked,*controls,'-lm','-o',shared],check=True)
                lib=C.CDLL(str(shared)); report['lean_reference']=reference_rows(lib,run,env)
                if a.captured: report['original_captures']=captured(lib,a.captured)
                if a.registered_build:
                    report['registered_float'],report['registered_fallback']=registered(a,tmp,checked)
    if a.report: a.report.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report['release']))


if __name__=='__main__':
    main()
