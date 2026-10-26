"""Replay Layer III scale factors against the pinned MPEG-1 and LSF decoder block."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(HERE.parent))
from reference import CACHE, REVISION
from spectral_check import between
from spectral_registered_check import link_shadow, shadow_cases
from frame_check import header, pack_bits


def scalar_block(template):
    return between(template, "            if (!s->lsf) {\n                uint8_t *sc;",
                   "            exponents_from_scale_factors")


def intensity_fixture():
    # MPEG-2.5, 8 kHz joint stereo. In each block layout, the right channel
    # selects intensity classes 3, 4, 5 with exactly one nonzero slen. The
    # left uses regular class 2 (preflag=1). Each channel then codes one
    # nonzero table-1 Huffman pair, with opposite signs on the two channels.
    frames=[]
    for block,mixed,left,right in [(0,0,10,(7,6,8)), (2,0,18,(12,9,12)), (2,1,18,(12,9,18))]:
        for sf,count in zip((2,362,490),right):
            fields=[(0,8),(0,2)]
            for n,compress in [(left,501),(count,sf)]:
                fields += [(n+3,12),(1,9),(240,8),(compress,9),(int(block!=0),1)]
                fields += ([(block,2),(mixed,1),(1,5),(0,5),(0,3),(0,3),(0,3)] if block
                           else [(1,5),(0,5),(0,5),(0,4),(0,3)])
                fields += [(0,1),(0,1)]
            payload=[((1<<left)-1,left),(2,3),((1<<count)-2,count),(3,3)]
            pad=-(left+count+6)%8
            if pad:
                payload.append((0,pad))
            frame=header(ver=0,rate=2,bitrate=8,mode=1,ext=1)+pack_bits(fields)+pack_bits(payload)
            frames.append(frame+bytes(576-len(frame)))
    return b"".join(frames)


def oracle(src):
    t = (src/"libavcodec/mpegaudiodec_template.c").read_text()
    common = (src/"libavcodec/mpegaudiodec_common.c").read_text()
    return '''
#include "libavcodec/get_bits.h"
#undef ff_dlog
#define ff_dlog(...) ((void)0)
#define MODE_EXT_I_STEREO 1
typedef struct {
    unsigned block_type, switch_point, scfsi, scalefac_compress, preflag;
    uint8_t scale_factors[40];
} Granule;
typedef struct { GetBitContext gb; Granule granules[2][2]; int lsf, mode_ext; } Decode;
''' + between(common,"const uint8_t ff_slen_table","/* mpegaudio layer 3 huffman tables */") + \
        between(t,"#define SPLIT(dst,sf,n)","static void exponents_from_scale_factors") + '''
void ref_scalefactors(const uint8_t *src,unsigned bytes,const uint8_t *prev,uint8_t *dst,
                      unsigned pos,unsigned lsf,unsigned sf,unsigned block,unsigned mixed,unsigned scfsi,
                      unsigned intensity,unsigned pre,unsigned *end,unsigned *out_pre) {
    Decode ctx={0}, *s=&ctx;
    unsigned ch = intensity;
    Granule *g = &s->granules[ch][1];
    int n, j, k, i;
    s->lsf=lsf; s->mode_ext = intensity ? MODE_EXT_I_STEREO : 0;
    g->scalefac_compress=sf; g->block_type=block; g->switch_point=mixed;
    g->scfsi=scfsi; g->preflag=pre;
    memcpy(s->granules[ch][0].scale_factors,prev,40);
    memcpy(g->scale_factors,dst,40);
    if (init_get_bits8(&s->gb,src,bytes)<0) abort();
    skip_bits_long(&s->gb,pos);
''' + scalar_block(t) + '''
    memcpy(dst,g->scale_factors,40);
    *end=get_bits_count(&s->gb); *out_pre=g->preflag;
}
'''


def registered(build, samples, tmp, cc, runtime):
    template = ((build/"src").resolve()/"libavcodec/mpegaudiodec_template.c").read_text()
    original = scalar_block(template)
    decl = '''
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
bool vive_mp3_scalefactors(const uint8_t*,size_t,const uint8_t*,size_t,uint8_t*,size_t,
                           uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,
                           uint64_t,uint64_t,uint64_t*,uint64_t*);
'''
    before = '''
            {
                uint8_t checked[40];
                uint64_t end, pre;
                int copy = !s->lsf && g->block_type != 2 && g->scfsi;
                int intensity = s->lsf && ch == 1 && (s->mode_ext & MODE_EXT_I_STEREO);
                memcpy(checked, g->scale_factors, sizeof checked);
                bool ok = vive_mp3_scalefactors(s->gb.buffer,(s->gb.size_in_bits+7)/8,
                    copy ? s->granules[ch][0].scale_factors : NULL,copy ? 40 : 0,checked,40,
                    bits_pos,g->part2_3_length,s->lsf,g->scalefac_compress,g->block_type,
                    g->switch_point,s->lsf ? 0 : g->scfsi,intensity,g->preflag,&end,&pre);
'''
    after = '''
                if (!ok || end != get_bits_count(&s->gb) || pre != g->preflag ||
                    memcmp(checked,g->scale_factors,sizeof checked)) abort();
                fprintf(stderr,"VIVE_SCALE %d %d %d %d %d %d %d\\n",
                        s->lsf,g->block_type,g->switch_point,copy,intensity,g->preflag,g->scalefac_compress);
            }
'''
    exe=link_shadow(build,tmp,decl+template.replace(original,before+original+after),("mp3_scalefactors",),cc,runtime)
    def collect(directory):
        rows=[]
        for row,hits in shadow_cases(build,directory,exe,b"VIVE_SCALE "):
            row.update(lsf=sum(n for (low,*_),n in hits.items() if low),
                       scfsi_copies=sum(n for (_,_,_,copy,_,_,_),n in hits.items() if copy),
                       lsf_intensity_right=sum(n for (_,_,_,_,intensity,_,_),n in hits.items() if intensity),
                       preflag=sum(n for (_,_,_,_,_,flag,_),n in hits.items() if flag))
            if row["lsf_intensity_right"]:
                row["intensity_profiles"]=sorted({(b,m,sf) for (_,b,m,_,intensity,_,sf) in hits if intensity})
            rows.append(row)
        return rows

    authored=tmp/"authored"
    authored.mkdir()
    (authored/"lsf-intensity.mp3").write_bytes(intensity_fixture())
    extra=collect(authored)
    profiles=[(b,m,sf) for b,m in [(0,0),(2,0),(2,1)] for sf in (2,362,490)]
    assert all(row["intensity_profiles"]==profiles and row["lsf_intensity_right"]==row["preflag"]>=9
               for row in extra), extra
    return collect(samples),extra


def main():
    p=argparse.ArgumentParser(description=__doc__)
    root=HERE.parents[2]
    p.add_argument("--native-c",type=Path,default=root/"core/.lake/build/bin/nativeC")
    p.add_argument("--compiler-revision",help="Git revision of the supplied nativeC build, when known.")
    p.add_argument("--runtime",type=Path)
    p.add_argument("--ffmpeg-build",type=Path,default=CACHE/"mpaudio-registered/stock",
                   help="Configured pinned build with its src link, config.h and get_bits reader.")
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("--samples",type=Path,help="Also compare every live fixed/float granule in these MP3/FATE files.")
    p.add_argument("--sanitize",action="store_true")
    p.add_argument("--report",type=Path)
    a=p.parse_args()
    runtime=a.runtime or a.native_c.resolve().parents[3]/"runtime"
    build=a.ffmpeg_build.resolve()
    src=(build/"src").resolve()
    with tempfile.TemporaryDirectory(prefix="vive-mpa-scalefactors-") as d:
        tmp=Path(d)
        ref=tmp/"oracle.c"
        ref.write_text(oracle(src))
        entries=[]
        for name in ("mp3_scalefactors","mp3_scalefactor_bits"):
            entry=tmp/(name+".c")
            with entry.open("wb") as f:
                subprocess.run([a.native_c.resolve(),"export",HERE/"scalefactors.vive",name,"vive_"+name],stdout=f,check=True)
            entries.append(entry)
        report={"ffmpeg_revision":REVISION,"compression_values":{"mpeg1":16,"lsf":512},
                "scfsi_masks":16,"bit_alignments":8,"block_types":[0,1,2,3],"switch_points":[0,1],
                "comparison":"All 40 scalefactor bytes, absolute bit cursor and effective preflag against the pinned scalar decoder and its get_bits reader."}
        if a.compiler_revision:
            report["compiler_revision"]=a.compiler_revision
        for key in (["release","asan_ubsan"] if a.sanitize else ["release"]):
            flags=[a.cc,"-std=c11","-O2","-DHAVE_AV_CONFIG_H","-I",build,"-I",src,"-I",src/"compat/stdbit","-I",runtime]
            if key=="asan_ubsan":
                flags+=["-fsanitize=address,undefined","-fno-sanitize-recover=all","-fno-omit-frame-pointer"]
            exe=tmp/key
            subprocess.run([*flags,HERE/"scalefactors_probe.c",*entries,ref,"-o",exe],check=True)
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
