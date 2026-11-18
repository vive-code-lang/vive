"""Observe both IMDCT call sites in the pinned decoder while it decodes actual packets."""
from collections import Counter
from pathlib import Path
import subprocess

from ports.ffmpeg.mpaudio.scalefactors_check import intensity_fixture
from ports.ffmpeg.mpaudio.spectral_registered_check import compile_command, make_command

COMPARE = r'''
#if USE_FLOATS
#include <stdbool.h>
bool vive_mp3_imdct_float(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t *);
static void compare_imdct(MPADecodeContext *s, GranuleDef *g, float *out, float *history, int conceal)
{
    GranuleDef ref = *g;
    DECLARE_ALIGNED(32,float, expected)[576];
    DECLARE_ALIGNED(32,float, overlap)[576];
    memcpy(overlap,history,sizeof(overlap));
    compute_imdct(s,&ref,expected,overlap);

    uint8_t scratch[144];
    uint64_t active;
    int order = s->mpadsp.imdct36_blocks_float != ff_imdct36_blocks_float;
    av_assert0(vive_mp3_imdct_float((uint8_t *)g->sb_hybrid,sizeof(g->sb_hybrid),
               (uint8_t *)history,sizeof(overlap),(uint8_t *)out,sizeof(expected),
               (const uint8_t *)ff_mdct_win_float,sizeof(ff_mdct_win_float),scratch,sizeof(scratch),
               g->block_type,g->switch_point,HAVE_BIGENDIAN,order,VIVE_TEST_FUSED,&active));
    av_assert0(!memcmp(g->sb_hybrid,ref.sb_hybrid,sizeof(g->sb_hybrid)));
    av_assert0(!memcmp(out,expected,sizeof(expected)));
    av_assert0(!memcmp(history,overlap,sizeof(overlap)));
    fprintf(stderr,"VIVE_IMDCT %d %d %d %d %d %"PRIu64"\n",order,g->block_type,
            g->switch_point,s->sample_rate_index,conceal,active);
}
#endif
'''


def build_observer(build, work, objects, fused, sanitizer, comparator=COMPARE):
    src = (build/'src/libavcodec').resolve()
    template = (src/'mpegaudiodec_template.c').read_text()
    call = 'compute_imdct(s, g, &s->sb_samples[ch][18 * gr][0], s->mdct_buf[ch]);'
    before, bypass, after = template.split(call)
    call_args = call.removeprefix('compute_imdct(').removesuffix(');')
    template = before + f'compare_imdct({call_args}, 1);' + bypass + f'compare_imdct({call_args}, 0);' + after
    marker = '/* main layer3 decoding function */'
    traced = work/'observed.c'
    traced.write_text(template.replace(marker,comparator+'\n'+marker))
    entry = work/'mpegaudiodec_float.c'
    entry.write_text((src/entry.name).read_text().replace('"mpegaudiodec_template.c"',f'"{traced}"'))
    unit = 'libavcodec/mpegaudiodec_float'
    command, original = compile_command(build,unit+'.c')
    command[command.index(original)] = entry
    obj = work/'observed.o'
    command[command.index('-o')+1] = obj
    if '-MF' in command: command[command.index('-MF')+1] = work/'observed.d'
    subprocess.run([command[0],'-I'+str(src),'-DVIVE_TEST_FUSED='+str(fused),*command[1:]],cwd=build,check=True)
    link = make_command(build,'ffmpeg_g','-W','libavcodec/libavcodec.a')
    exe = work/'ffmpeg-shadow'
    link[link.index('-o')+1] = exe
    pos = link.index('-lavcodec') if '-lavcodec' in link else link.index('libavcodec/libavcodec.a')
    link[pos:pos] = [obj,*objects]
    subprocess.run([*link,*sanitizer],cwd=build,check=True)
    return exe


def run(build, work, checked, samples, fused, sanitizer):
    exe = build_observer(build, work, [checked], fused, sanitizer)
    authored = work/'intensity-8khz.mp3'
    authored.write_bytes(intensity_fixture())
    inputs = sorted(samples.rglob('*.mp3')) + sorted(samples.rglob('*.bit')) + [authored]
    totals = Counter()
    for path in inputs:
        for dispatch,flags in [('auto',[]),('scalar',['-cpuflags','0'])]:
            args = ['-v','error',*flags,'-threads','1','-c:a','mp3float','-f','mp3',
                    '-i',path,'-f','f32le','pipe:1']
            reference = subprocess.run([build/'ffmpeg',*args],capture_output=True,check=True)
            observed = subprocess.run([exe,*args],capture_output=True)
            if observed.returncode or reference.stdout != observed.stdout or not observed.stdout:
                raise RuntimeError((path.name,dispatch,observed.returncode,observed.stderr[-1500:]))
            hits = [list(map(int,line.split()[1:])) for line in observed.stderr.splitlines()
                    if line.startswith(b'VIVE_IMDCT ')]
            assert hits, path
            totals['decodes'] += 1
            totals['granules'] += len(hits)
            totals['concealed'] += sum(row[4] for row in hits)
            totals['mixed_short'] += sum(row[1] == 2 and row[2] for row in hits)
            totals['pcm_bytes'] += len(observed.stdout)
    return dict(totals)
