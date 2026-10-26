"""Compare the real fixed decoder's joint-stereo call, then synthesize from the checked planes."""
from collections import Counter
import re
import subprocess

from frame_check import header, pack_bits
from scalefactors_check import intensity_fixture
from spectral_registered_check import link_shadow
from stereo_check import counted

CONFORMANCE_REVISION = 'ea99364f61c14656440e8d77e9c233ccf3124633'
CONFORMANCE_FILES = ('l3-he_mode.bit', 'l3-test45.bit', 'l3-test46.bit')

DECL = '''
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
static _Thread_local int stereo_intensity_lines, stereo_nonzero_intensity;
#if !USE_FLOATS
bool vive_mp3_stereo_fixed(uint8_t*,size_t,uint8_t*,size_t,const uint8_t*,size_t,uint64_t,uint64_t,
                           uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
#endif
'''
SHADOW = '''
#if !USE_FLOATS
static void compare_stereo(MPADecodeContext *s, GranuleDef *g0, GranuleDef *g1) {
    GranuleDef scalar0=*g0, scalar1=*g1;
    uint64_t lines;
    stereo_intensity_lines=stereo_nonzero_intensity=0;
    compute_stereo(s,&scalar0,&scalar1);
    if (!vive_mp3_stereo_fixed((uint8_t*)g0->sb_hybrid,sizeof g0->sb_hybrid,
                               (uint8_t*)g1->sb_hybrid,sizeof g1->sb_hybrid,
                               g1->scale_factors,sizeof g1->scale_factors,s->sample_rate_index,
                               g1->block_type,g1->switch_point,s->lsf,g1->scalefac_compress,
                               s->mode_ext,HAVE_BIGENDIAN,&lines) || lines!=stereo_intensity_lines ||
        memcmp(g0->sb_hybrid,scalar0.sb_hybrid,sizeof g0->sb_hybrid) ||
        memcmp(g1->sb_hybrid,scalar1.sb_hybrid,sizeof g1->sb_hybrid)) abort();
    fprintf(stderr,"VIVE_STEREO %d %d %d %d %d %d %llu %d\\n",s->sample_rate_index,g1->block_type,
            g1->switch_point,s->lsf,g1->scalefac_compress&1,s->mode_ext,
            (unsigned long long)lines,stereo_nonzero_intensity);
}
#endif
'''


def instrument(template):
    start=template.index('#define ISQRT2')
    end=template.index('#if USE_FLOATS\n#if HAVE_MIPSFPU',start)
    stereo=counted(template[start:end])
    value='tmp0    = tab0[j];'
    # Only the intensity loops have the two coefficient products below.
    stereo, hits = re.subn(r'(tmp0    = tab0\[j\];)(\n\s+tab0\[j\] = MULLx\(tmp0, v1,)',
                           r'\1 stereo_nonzero_intensity += tmp0 != 0;\2',stereo)
    assert hits==2 and stereo.count(value)==4
    call='compute_stereo(s, &s->granules[0][gr], &s->granules[1][gr]);'
    assert template.count(call)==1
    return DECL+(template[:start]+stereo+SHADOW+template[end:]).replace(call,f'''
#if USE_FLOATS
            {call}
#else
            compare_stereo(s, &s->granules[0][gr], &s->granules[1][gr]);
#endif''')


def joint_fixture(lsf):
    # The left has one signed table-1 pair. The right codes no Huffman
    # lines, exposing the nonzero left value to genuine intensity gains.
    # Ext 0 and 2 exercise ungained/MS controls in the same packet stream.
    frames=[]
    for block,mixed in ((0,0),(2,0),(2,1)):
        for ext in range(4):
            for parity in (0,1):
                fields=[(0,8),(0,2)] if lsf else [(0,9),(0,3),(0,4),(0,4)]
                payload=[]
                for gr in range(1 if lsf else 2):
                    for ch in range(2):
                        if ch==0:
                            compress,part,pairs=0,3,1
                            payload.append((2+gr,3))
                        elif lsf and ext&1:
                            compress=72+parity  # class 3; one bit in the first group
                            part=7 if block==0 else 6 if mixed else 12
                            pairs=0
                            payload.append(((1<<part)-1,part))
                        elif not lsf:
                            compress=4  # MPEG-1 slen1=3, slen2=0
                            factors=11 if block==0 else 17 if mixed else 18
                            part=3*factors
                            pairs=0
                            payload.extend([((2+gr+parity)%7,3)]*factors)
                        else:
                            compress,part,pairs=0,0,0
                        fields += [(part,12),(pairs,9),(235,8),(compress,9 if lsf else 4),(int(block!=0),1)]
                        fields += ([(block,2),(mixed,1),(1,5),(0,5),(0,3),(0,3),(0,3)] if block else
                                   [(1,5),(0,5),(0,5),(0,4),(0,3)])
                        if not lsf:
                            fields.append((0,1))
                        fields += [(0,1),(0,1)]
                pad=-sum(n for _,n in payload)%8
                if pad: payload.append((0,pad))
                frame=(header(ver=0,rate=2,bitrate=8,mode=1,ext=ext) if lsf else
                       header(ver=3,rate=0,bitrate=9,mode=1,ext=ext))+pack_bits(fields)+pack_bits(payload)
                frames.append(frame+bytes((576 if lsf else 417)-len(frame)))
    return b''.join(frames)


def registered(build,samples,tmp,cc,runtime,conformance=None):
    template=((build/'src').resolve()/'libavcodec/mpegaudiodec_template.c').read_text()
    exe=link_shadow(build,tmp,instrument(template),('mp3_stereo_fixed',),cc,runtime)
    authored=tmp/'authored'
    authored.mkdir()
    for name,data in [('lsf-intensity',intensity_fixture()),('joint-mpeg1',joint_fixture(False)),
                      ('joint-lsf',joint_fixture(True))]:
        (authored/(name+'.mp3')).write_bytes(data)
    files=sorted(samples.rglob('*.mp3'))+sorted((samples/'mp3-conformance').glob('*.bit'))
    assert files
    external=[conformance/name for name in CONFORMANCE_FILES] if conformance else []
    rows=[]
    for path in [*files,*sorted(authored.glob('*.mp3')),*external]:
        args=['-v','error','-c:a','mp3','-f','mp3','-i',path,'-f','s16le','pipe:1']
        actual=subprocess.run([exe,*args],capture_output=True,check=True)
        stock=subprocess.run([build/'ffmpeg',*args],capture_output=True,check=True)
        assert actual.stdout==stock.stdout and actual.stdout,path
        hits=Counter(tuple(map(int,line.split()[1:])) for line in actual.stderr.splitlines()
                     if line.startswith(b'VIVE_STEREO '))
        ext={mode:sum(n for k,n in hits.items() if k[5]==mode) for mode in range(4)}
        name=('minimp3/vectors/'+path.name if path in external else 'authored/'+path.name if path.parent==authored else
              str(path.relative_to(samples)))
        row={'file':name,
             'pcm_bytes':len(actual.stdout), 'joint_granules':sum(hits.values()), 'mode_extension_counts':ext,
             'intensity_lines':sum(k[6]*n for k,n in hits.items()),
             'nonzero_intensity_input_lines':sum(k[7]*n for k,n in hits.items()),
             'mixed_short':sum(n for k,n in hits.items() if k[1]==2 and k[2]),
             'mixed_8khz':sum(n for k,n in hits.items() if k[0]==8 and k[1]==2 and k[2])}
        if path.parent==authored and path.stem.startswith('joint-'):
            assert all(ext.values()) and row['nonzero_intensity_input_lines'] and any(stock.stdout),row
            for shape in [(0,0),(2,0),(2,1)]:
                for mode in (1,3):
                    for parity in ((0,1) if path.stem=='joint-lsf' else (0,)):
                        assert any(k[1:3]==shape and k[5]==mode and k[7]>0 and
                                   (path.stem!='joint-lsf' or k[4]==parity) for k in hits), (row,shape,mode,parity)
        if path in external:
            assert row['nonzero_intensity_input_lines']>0, row
        rows.append(row)
    return rows
