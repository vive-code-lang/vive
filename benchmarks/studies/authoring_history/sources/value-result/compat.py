"""Compare existing R46 provider roots across the old and new compiler through normal emission."""
from pathlib import Path
import json
import os
import subprocess
import sys

def compare(old,new,project,sequence,out):
    out.mkdir(parents=True,exist_ok=True)
    ports=project/'ports/ffmpeg'
    std=project/'core/std'
    runtime=project/'core/runtime'
    env=os.environ|{'VIVE_STDLIB':str(std)}
    rows=(
        ('silence_extent','avfilter/silencedetect/silencedetect.vive',False,False),
        ('silence_transition','avfilter/silencedetect/silencedetect.vive',False,False),
        ('av1_obu_header','av1_obu/header.vive',False,False),
        ('metric_reduce','avfilter/audio_metrics/samples.vive',False,False),
        ('metric_reduce','avfilter/audio_metrics/samples.vive',True,False),
        ('spatial_rank','avfilter/spatial_median/pixels.vive',False,True),
    )
    result={}
    commands=[]
    def call(cmd,code=0):
        cmd=list(map(str,cmd))
        proc=subprocess.run(cmd,env=env,capture_output=True)
        commands.append(dict(argv=cmd,status=proc.returncode,stderr=proc.stderr.decode()))
        assert proc.returncode==code,(cmd,proc.returncode,proc.stderr[-1200:])
        return proc.stdout
    for proc,path,prefer_inline,ambient in rows:
        source=ports/path
        symbol='vive_'+proc
        label=proc+('-inline-private' if prefer_inline else '')
        for placement in ('external','embedded'):
            arms={}
            for arm,bin in (('old',old),('new',new)):
                dest=out/label/placement/arm
                dest.mkdir(parents=True,exist_ok=True)
                command=[bin,'export',source,proc,symbol] if placement=='external' else [bin,'export-local','--host-prototypes',source,proc,symbol]
                if prefer_inline: command.append('--inline-private')
                if ambient: command+=['--trust-foreign-module',std/'ambient_f32.vive']
                if proc=='metric_reduce': command+=['--trust-foreign-module',source]
                code=call(command)
                (dest/'generated.c').write_bytes(code)
                source_unit=dest/'unit.c'
                declarations=b''
                if proc=='metric_reduce' and placement=='embedded':
                    header=(source.parent/'vive_audio_metrics.h').read_text().splitlines()
                    providers=[s for s in header if s.startswith('bool ff_vive_metric_')]
                    declarations=('#include <stdint.h>\n#include <stdbool.h>\n'+'\n'.join(providers)+'\n').encode()
                source_unit.write_bytes(declarations+code+(f'\n__typeof__({symbol}) *const root_address = {symbol};\n'.encode() if placement=='embedded' else b''))
                cc=['/usr/bin/clang-18','-std=c11','-O2','-fPIC','-ffp-contract=off','-I',runtime]
                if ambient: cc+=['-include',runtime/'ambient_f32.h','-frounding-math']
                obj=dest/'unit.o'
                call([*cc,'-c',source_unit,'-o',obj])
                arms[arm]=code,obj.read_bytes()
            assert arms['old']==arms['new'],(label,placement,len(arms['old'][0]),len(arms['new'][0]))
            result[label+'/'+placement]=dict(c_bytes=len(arms['new'][0]),object_bytes=len(arms['new'][1]),
                                             c_exact=True,object_exact=True)
    for name,src in (('old',old),('new',new)):
        q=ports/'avfilter/spatial_median/pixels.vive'
        err=subprocess.run([src,'export',q,'spatial_rank','vive_spatial_rank'],env=env,capture_output=True)
        assert err.returncode and not err.stdout and b'vv_ambient_f32' in err.stderr,(name,err)
        (out/(name+'-untrusted.stderr')).write_bytes(err.stderr)
    assert (out/'old-untrusted.stderr').read_bytes()==(out/'new-untrusted.stderr').read_bytes()
    actual=out/'producer';actual.mkdir(exist_ok=True)
    name='vive_av1_config_record'
    call([new,'export-many',sequence,actual,'av1_config_record',name,'--value-root',name])
    source=actual/'actor.c'
    source.write_text("""#include "vive_av1_config_record.h"
#include <assert.h>
#include <stdio.h>
int main(void) {
   uint8_t wire[] = {0x81, 0xa3, 0xe5, 0xff};
   struct vive_av1_config_record_result r = vive_av1_config_record(wire,4);
   assert(r.ok && r.out_profile == 5 && r.out_level == 3 && r.out_tier == 1 && r.out_depth == 12);
   assert(r.out_mono == 0 && r.out_chroma_x == 0 && r.out_chroma_y == 1 && r.out_position == 1);
   r = vive_av1_config_record(wire,3);
   assert(!r.ok && !r.out_depth && !r.out_profile && !r.out_level);
   puts("vive_av1_config_record returned the fixed fields and refused a truncated record");
}
""")
    call(['/usr/bin/clang-18','-std=c11','-O2','-I',actual,'-I',runtime,source,actual/(name+'.c'),'-o',actual/'actor'])
    message=call([actual/'actor']).decode().strip()
    result=dict(default_exports=result,untrusted_refused=True,exact_producer_symbol=message)
    (out/'results.json').write_text(json.dumps(result,indent=2)+'\n')
    (out/'commands.json').write_text(json.dumps(commands,indent=2)+'\n')
    print(json.dumps(result),flush=True)

if __name__=='__main__':
    compare(*map(Path,sys.argv[1:]))
