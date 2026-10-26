"""Compare all Layer III exponent words with the pinned scalar expansion."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(HERE.parent))
from reference import CACHE, REVISION
from scalefactors_check import intensity_fixture
from spectral_check import between
from spectral_registered_check import link_shadow, shadow_cases


def oracle(src):
    template=(src/"mpegaudiodec_template.c").read_text()
    common=(src/"mpegaudiodec_common.c").read_text()
    return '''
#include <stdint.h>
#include <string.h>
#define avpriv_request_sample(...) ((void)0)
typedef struct { int sample_rate_index; } MPADecodeContext;
typedef struct {
    int block_type, switch_point, long_end, short_start, global_gain, scalefac_scale, preflag, subblock_gain[3];
    uint8_t scale_factors[40];
} GranuleDef;
''' + between(common,"const uint8_t ff_band_size_long","uint16_t ff_band_index_long") + \
        between(common,"const uint8_t ff_mpa_pretab","static av_cold void mpegaudiodec_common_init_static") + \
        between(template,"static void compute_band_indexes","/* layer 1 unscaling */") + \
        between(template,"static void exponents_from_scale_factors","static void switch_buffer") + '''
void ref_exponents(const uint8_t *factors,int16_t *dst,unsigned rate,unsigned block,unsigned mixed,
                   int gain,unsigned scale,unsigned pre,unsigned g0,unsigned g1,unsigned g2) {
    MPADecodeContext s={.sample_rate_index=rate};
    GranuleDef g={.block_type=block,.switch_point=mixed,.global_gain=gain,.scalefac_scale=scale,
                  .preflag=pre,.subblock_gain={g0,g1,g2}};
    memcpy(g.scale_factors,factors,40);
    compute_band_indexes(&s,&g);
    exponents_from_scale_factors(&s,&g,dst);
}
'''


def registered(build,samples,tmp,cc,runtime):
    template=((build/"src").resolve()/"libavcodec/mpegaudiodec_template.c").read_text()
    site="            exponents_from_scale_factors(s, g, exponents);"
    assert template.count(site)==1
    decl='''
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
bool vive_mp3_exponents(const uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t,
                        uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
'''
    shadow='''
            {
                uint8_t checked[576*2];
                uint64_t bytes;
                int short_block = g->block_type == 2;
                if (!vive_mp3_exponents(g->scale_factors,40,checked,sizeof checked,s->sample_rate_index,
                        g->block_type,g->switch_point,(uint64_t)g->global_gain,g->scalefac_scale,
                        g->preflag,short_block ? g->subblock_gain[0] : 0,short_block ? g->subblock_gain[1] : 0,
                        short_block ? g->subblock_gain[2] : 0,HAVE_BIGENDIAN,&bytes)) abort();
                exponents_from_scale_factors(s, g, exponents);
                if (bytes != sizeof checked || memcmp(checked, exponents, sizeof checked)) abort();
                fprintf(stderr,"VIVE_EXP %d %d %d %d\\n",s->sample_rate_index,g->block_type,g->switch_point,g->preflag);
            }
'''
    exe=link_shadow(build,tmp,decl+template.replace(site,shadow),("mp3_exponents",),cc,runtime)
    def collect(directory):
        rows=[]
        for row,hits in shadow_cases(build,directory,exe,b"VIVE_EXP "):
            row.update(short=sum(n for (_,block,_,_),n in hits.items() if block==2),
                       mixed_8khz=sum(n for (rate,b,m,_),n in hits.items() if rate==8 and b==2 and m),
                       preflag=sum(n for (*_,flag),n in hits.items() if flag))
            rows.append(row)
        return rows
    authored=tmp/"authored"
    authored.mkdir()
    (authored/"lsf-intensity.mp3").write_bytes(intensity_fixture())
    extra=collect(authored)
    assert all(r["mixed_8khz"]==6 for r in extra),extra
    return collect(samples),extra


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native-c",type=Path,default=HERE.parents[2]/"core/.lake/build/bin/nativeC")
    p.add_argument("--runtime",type=Path)
    p.add_argument("--compiler-revision")
    p.add_argument("--ffmpeg-build",type=Path,default=CACHE/"mpaudio-registered/stock")
    p.add_argument("--samples",type=Path)
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("--sanitize",action="store_true")
    p.add_argument("--report",type=Path)
    a=p.parse_args()
    build=a.ffmpeg_build.resolve()
    runtime=a.runtime or a.native_c.resolve().parents[3]/"runtime"
    with tempfile.TemporaryDirectory(prefix="vive-mpa-exponents-") as d:
        tmp=Path(d)
        c=tmp/"mp3_exponents.c"
        with c.open("wb") as f:
            subprocess.run([a.native_c.resolve(),"export",HERE/"exponents.vive","mp3_exponents","vive_mp3_exponents"],
                           stdout=f,check=True)
        ref=tmp/"oracle.c"
        ref.write_text(oracle((build/"src/libavcodec").resolve()))
        report={"ffmpeg_revision":REVISION,"gain_cases":[-2,-1,0,210,253,255],
                "rate_indices":list(range(9)),"block_types":[0,1,2,3],"switch_points":[0,1],
                "comparison":"All 576 signed 16-bit words against exponents_from_scale_factors on both byte orders.",
                "mixed_prefix_lines":{"rate_0_through_7":36,"rate_8":72}}
        if a.compiler_revision:
            report["compiler_revision"]=a.compiler_revision
        for key in (["release","asan_ubsan"] if a.sanitize else ["release"]):
            flags=[a.cc,"-std=c11","-O2","-I",runtime]
            if key=="asan_ubsan":
                flags+=["-fsanitize=address,undefined","-fno-sanitize-recover=all","-fno-omit-frame-pointer"]
            exe=tmp/key
            subprocess.run([*flags,HERE/"exponents_probe.c",c,ref,"-o",exe],check=True)
            report[key]=json.loads(subprocess.check_output([exe]))
        if a.sanitize:
            assert report["release"]==report["asan_ubsan"]
        if a.samples:
            report["registered"],report["authored_8khz_intensity"]=registered(build,a.samples.resolve(),tmp,a.cc,runtime)
    if a.report:
        a.report.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report["release"]))


if __name__=="__main__":
    main()
