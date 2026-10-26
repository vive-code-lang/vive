"""Run the checked fixed IMDCT and a scalar shadow in both registered call sites."""
from collections import Counter
import subprocess

from scalefactors_check import intensity_fixture
from spectral_registered_check import link_shadow

DECL = '''
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#if !USE_FLOATS
static _Thread_local int imdct_reference_bands;
bool vive_mp3_imdct_fixed(uint8_t*,size_t,uint8_t*,size_t,uint8_t*,size_t,const uint8_t*,size_t,
                          uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t*);
#endif
'''
SHADOW = '''
#if !USE_FLOATS
static void compare_fixed_imdct(MPADecodeContext *s, GranuleDef *g, int *out, int *buf, int conceal)
{
    int reference_out[576], reference_buf[576];
    uint8_t scratch[72];
    uint64_t bands;
    GranuleDef scalar = *g;
    MPADSPContext dispatch = s->mpadsp;
    memcpy(reference_out, out, sizeof reference_out);
    memcpy(reference_buf, buf, sizeof reference_buf);
    s->mpadsp.imdct36_blocks_fixed = ff_imdct36_blocks_fixed;
    compute_imdct(s, &scalar, reference_out, reference_buf);
    s->mpadsp = dispatch;
    if (!vive_mp3_imdct_fixed((uint8_t*)g->sb_hybrid, sizeof g->sb_hybrid, (uint8_t*)buf, sizeof reference_buf,
                              (uint8_t*)out, sizeof reference_out, (const uint8_t*)ff_mdct_win_fixed,
                              sizeof ff_mdct_win_fixed, scratch, sizeof scratch, g->block_type,
                              g->switch_point, HAVE_BIGENDIAN, &bands) || bands != imdct_reference_bands ||
        memcmp(g->sb_hybrid, scalar.sb_hybrid, sizeof scalar.sb_hybrid) ||
        memcmp(out, reference_out, sizeof reference_out) || memcmp(buf, reference_buf, sizeof reference_buf)) abort();
    fprintf(stderr, "VIVE_IMDCT %d %d %d %llu %d\\n", s->sample_rate_index, g->block_type,
            g->switch_point, (unsigned long long)bands, conceal);
}
#endif
'''


def instrument(template):
    limit = '    sblimit = ((ptr - g->sb_hybrid) / 18) + 1;'
    assert template.count(limit) == 1
    template = template.replace(limit, limit+'\n#if !USE_FLOATS\n    imdct_reference_bands = sblimit;\n#endif')
    marker = '/* main layer3 decoding function */'
    assert template.count(marker) == 1
    template = template.replace(marker, SHADOW+'\n'+marker)
    call = 'compute_imdct(s, g, &s->sb_samples[ch][18 * gr][0], s->mdct_buf[ch]);'
    assert template.count(call) == 2
    parts = template.split(call)
    sites = [f'''\n#if USE_FLOATS
            {call}
#else
            compare_fixed_imdct(s, g, &s->sb_samples[ch][18 * gr][0], s->mdct_buf[ch], {conceal});
#endif''' for conceal in (1, 0)]
    return DECL + parts[0] + sites[0] + parts[1] + sites[1] + parts[2]


def registered(build, samples, tmp, cc, runtime):
    template = ((build/'src').resolve()/'libavcodec/mpegaudiodec_template.c').read_text()
    exe = link_shadow(build, tmp, instrument(template), ('mp3_imdct_fixed',), cc, runtime)
    authored = tmp/'lsf-intensity.mp3'
    authored.write_bytes(intensity_fixture())
    files = sorted(samples.rglob('*.mp3')) + sorted((samples/'mp3-conformance').glob('*.bit'))
    assert files
    rows = []
    for path in [*files, authored]:
        args = ['-v','error','-c:a','mp3','-f','mp3','-i',path,'-f','s16le','pipe:1']
        actual = subprocess.run([exe,*args],capture_output=True,check=True)
        stock = subprocess.run([build/'ffmpeg',*args],capture_output=True,check=True)
        assert actual.stdout == stock.stdout and actual.stdout, path
        hits = Counter(tuple(map(int,line.split()[1:])) for line in actual.stderr.splitlines()
                       if line.startswith(b'VIVE_IMDCT '))
        assert hits, path
        rows.append({'file': str(path.relative_to(samples)) if path != authored else 'authored/lsf-intensity.mp3',
                     'pcm_bytes':len(actual.stdout), 'granules':sum(hits.values()),
                     'concealed':sum(n for (*_,c),n in hits.items() if c),
                     'short':sum(n for (_,b,_,_,_),n in hits.items() if b == 2),
                     'mixed_short':sum(n for (_,b,m,_,_),n in hits.items() if b == 2 and m),
                     'mixed_8khz':sum(n for (r,b,m,_,_),n in hits.items() if r==8 and b==2 and m),
                     'active_band_range':[min(k[3] for k in hits),max(k[3] for k in hits)],
                     'drained_band_columns':sum((32-k[3])*n for k,n in hits.items())})
    assert rows[-1]['mixed_8khz']==6 and sum(row['concealed'] for row in rows)>0
    return rows
