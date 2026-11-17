"""Compare fixed and float Layer III stereo planes with FFmpeg's pinned scalar decoder."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
from reference import CACHE, REVISION
from spectral_check import between


def counted(stereo):
    # Observe only the two existing intensity loops, long and short.
    site = 'v1 = is_tab[0][sf];'
    assert stereo.count(site) == 2
    return stereo.replace(site, 'stereo_intensity_lines += len; '+site)


def oracle(src):
    dec = (src/'mpegaudiodec_template.c').read_text()
    fixed = (src/'mpegaudiodec_fixed.c').read_text()
    floating = (src/'mpegaudiodec_float.c').read_text()
    utility = (src.parent/'libavutil/float_dsp.c').read_text()
    common = (src/'mpegaudiodec_common.c').read_text()
    math = (src/'mathops.h').read_text()
    return '\n'.join(['''
#include <stdint.h>
#include <string.h>
#include <math.h>
#define USE_FLOATS VIVE_STEREO_FLOAT
#define FRAC_BITS 23
#define FRAC_ONE (1<<FRAC_BITS)
#define MODE_EXT_I_STEREO 1
#define MODE_EXT_MS_STEREO 2
#if USE_FLOATS
#define INTFLOAT float
#define SUINTFLOAT float
#else
#define INTFLOAT int32_t
#define SUINTFLOAT unsigned
#endif
#define ff_dlog(...) ((void)0)
#define avpriv_request_sample(...) ((void)0)
typedef struct { int sample_rate_index, mode_ext, lsf; void (*butterflies_float)(float *, float *, int); } MPADecodeContext;
typedef struct {
    int block_type, switch_point, long_end, short_start, scalefac_compress;
    uint8_t scale_factors[40];
    INTFLOAT sb_hybrid[576];
} GranuleDef;
static INTFLOAT is_table_lsf[2][2][16];
static unsigned stereo_intensity_lines;
''', between(utility, 'static void butterflies_float_c', '\n}\n') + '\n}',
        '#if USE_FLOATS',
        between(floating, '#define FIXR(x)', '#define FIXHR(x)'),
        between(floating, '#define MULLx(x, y, s)', '#define RENAME'),
        between(floating, 'static const float is_table', '/* Antialiasing table.'),
        '#else', between(math, '#ifndef MUL64', '#ifndef MULH'),
        between(fixed, '#define FIXR(a)', '#define FIXHR(a)'),
        between(fixed, '#define MULLx(x, y, s)', '#define RENAME'),
        between(fixed, 'static const int32_t is_table', '/* Antialiasing table.'),
        '#endif', between(common,'const uint8_t ff_band_size_long','uint16_t ff_band_index_long'),
        between(dec,'static void compute_band_indexes','/* layer 1 unscaling */'),
        counted(between(dec,'#define ISQRT2', '#if USE_FLOATS\n#if HAVE_MIPSFPU')),
        'void ref_init(void) { int i,j;',
        between(dec[dec.index('    mpegaudio_tableinit();'):], '    for (i = 0; i < 16; i++)', '    RENAME(ff_mpa_synth_init)();'),
        '''}
unsigned ref_stereo(int32_t *left,int32_t *right,const uint8_t *sf,unsigned rate,unsigned block,
                    unsigned mixed,unsigned lsf,unsigned compress,unsigned mode) {
    MPADecodeContext s={.sample_rate_index=rate,.mode_ext=mode,.lsf=lsf,.butterflies_float=butterflies_float_c};
    GranuleDef g0={0}, g1={.block_type=block,.switch_point=mixed,.scalefac_compress=compress};
    memcpy(g0.sb_hybrid,left,sizeof g0.sb_hybrid);
    memcpy(g1.sb_hybrid,right,sizeof g1.sb_hybrid);
    memcpy(g1.scale_factors,sf,sizeof g1.scale_factors);
    compute_band_indexes(&s,&g1);
    stereo_intensity_lines=0;
    compute_stereo(&s,&g0,&g1);
    memcpy(left,g0.sb_hybrid,sizeof g0.sb_hybrid);
    memcpy(right,g1.sb_hybrid,sizeof g1.sb_hybrid);
    return stereo_intensity_lines;
}
'''])


def run(a, tmp, sanitized):
    flags = [a.cc, '-std=c11', '-O2', '-I', a.runtime]
    if sanitized:
        flags += ['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']
    results = {}
    for floating, kind in enumerate(('fixed', 'float')):
        exe = tmp / ('stereo-' + kind)
        subprocess.run([*flags, '-DVIVE_STEREO_FLOAT=' + str(floating), HERE/'stereo_probe.c',
                        tmp/'stereo-oracle.c', tmp/f'mp3_stereo_{kind}.c', '-lm', '-o', exe], check=True)
        results[kind] = json.loads(subprocess.check_output([exe]))
    return results


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c', type=Path, default=HERE.parents[2]/'core/.lake/build/bin/nativeC')
    p.add_argument('--compiler-revision')
    p.add_argument('--runtime', type=Path)
    p.add_argument('--upstream', type=Path, default=CACHE/('FFmpeg-'+REVISION))
    p.add_argument('--registered-build',type=Path,help='Pinned FFmpeg build with the fixed MP3 decoder.')
    p.add_argument('--samples',type=Path,help='Directory of MP3 streams and mp3-conformance BIT files.')
    p.add_argument('--conformance-vectors',type=Path,help='Directory with original minimp3 l3-he_mode.bit, l3-test45.bit and l3-test46.bit.')
    p.add_argument('--cc', default=os.environ.get('CC','cc'))
    p.add_argument('--sanitize', action='store_true')
    p.add_argument('--report', type=Path)
    a = p.parse_args()
    if bool(a.registered_build) != bool(a.samples):
        p.error('--registered-build and --samples are used together')
    if a.conformance_vectors and not a.registered_build:
        p.error('--conformance-vectors requires --registered-build and --samples')
    a.runtime = (a.runtime or a.native_c.resolve().parents[3]/'runtime').resolve()
    with tempfile.TemporaryDirectory(prefix='vive-mp3-stereo-') as directory:
        tmp = Path(directory)
        (tmp/'stereo-oracle.c').write_text(oracle(a.upstream/'libavcodec'))
        for kind in ('fixed', 'float'):
            entry = 'mp3_stereo_' + kind
            with (tmp/(entry + '.c')).open('wb') as dest:
                subprocess.run([a.native_c.resolve(), 'export', HERE/'stereo.vive', entry, 'vive_' + entry],
                               stdout=dest, check=True)
        report = {'ffmpeg_revision':REVISION, 'comparison':'Both S32 or binary32 planes (576 samples each) and the number of original intensity-scaled spectral lines.',
                  'rates':list(range(9)), 'block_types':[0,1,2,3], 'switch_points':[0,1], 'mode_extensions':[0,1,2,3],
                  'lsf':[0,1], 'byte_orders':['little','big'], 'release':run(a,tmp,False)}
        if a.compiler_revision:
            report['compiler_revision'] = a.compiler_revision
        if a.sanitize:
            report['asan_ubsan'] = run(a,tmp,True)
            assert report['release'] == report['asan_ubsan']
        if a.registered_build:
            from stereo_registered_check import CONFORMANCE_FILES, CONFORMANCE_REVISION, registered
            report['registered_fixed'] = registered(a.registered_build.resolve(),a.samples.resolve(),tmp,a.cc,a.runtime,
                                                    a.conformance_vectors.resolve() if a.conformance_vectors else None)
            if a.conformance_vectors:
                report['independent_inputs'] = {'source':f'https://github.com/lieff/minimp3/tree/{CONFORMANCE_REVISION}/vectors',
                                                'files':list(CONFORMANCE_FILES)}
    if a.report:
        a.report.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report['release']))


if __name__ == '__main__':
    main()
