"""Compare the fixed Layer III transforms and overlap with FFmpeg's pinned scalar C."""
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


def oracle(src):
    dsp = (src / 'mpegaudiodsp_template.c').read_text()
    dec = (src / 'mpegaudiodec_template.c').read_text()
    init = (src / 'mpegaudiodsp.c').read_text()
    math = (src / 'mathops.h').read_text()
    return '\n'.join(['''
#include <math.h>
#include <stdint.h>
#include <string.h>
#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif
#define FRAC_BITS 23
#define FRAC_ONE (1<<FRAC_BITS)
#define SBLIMIT 32
#define MDCT_BUF_SIZE 40
#define IMDCT_SCALAR 1.759
#define RENAME(n) n##_fixed
#define av_always_inline inline
#define av_cold
#define SUINTFLOAT unsigned
#define INTFLOAT int32_t
static int32_t ff_mdct_win_fixed[8][MDCT_BUF_SIZE];
static float ff_mdct_win_float[8][MDCT_BUF_SIZE];
''', between(math, '#ifndef MUL64', '#ifndef UMULH'),
        between(dsp, '#   define MULH3(x, y, s)', '#endif'),
        between(init, 'static av_cold void mpadsp_init_tabs', 'av_cold void ff_mpadsp_init('),
        dsp[dsp.index('/* cos(pi*i/18)'):], '''
#undef C3
#undef C4
#undef C5
#undef C6
''', between(dec, '#define C3 FIXHR', 'static int handle_crc'), '''
typedef struct { int block_type, switch_point; int32_t sb_hybrid[576]; } GranuleDef;
typedef struct { struct { void (*imdct36_blocks_fixed)(int32_t*,int32_t*,int32_t*,int,int,int); } mpadsp; } MPADecodeContext;
''', between(dec, 'static void compute_imdct', '/* main layer3 decoding function */'), '''
void ref_windows(int32_t table[8][40]) {
    mpadsp_init_tabs();
    memcpy(table,ff_mdct_win_fixed,sizeof ff_mdct_win_fixed);
}
void ref_long(uint32_t *hybrid,int32_t *buf,int32_t *out,int32_t *win) {
    imdct36(out,buf,hybrid,win);
}
void ref_short(uint32_t *hybrid,int32_t *out) { imdct12(out,hybrid); }
void ref_granule(int32_t *hybrid,int32_t *buf,int32_t *out,int block,int mixed) {
    MPADecodeContext s={.mpadsp.imdct36_blocks_fixed=ff_imdct36_blocks_fixed};
    GranuleDef g={.block_type=block,.switch_point=mixed};
    memcpy(g.sb_hybrid,hybrid,sizeof g.sb_hybrid);
    compute_imdct(&s,&g,out,buf);
    memcpy(hybrid,g.sb_hybrid,sizeof g.sb_hybrid);
}
'''])


def run(a, tmp, entries, sanitized):
    flags = [a.cc, '-std=c11', '-O2', '-I', a.runtime]
    if sanitized:
        flags += ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']
    # Deliberately extreme previous overlap can overflow the C signed output
    # addition. Define just this oracle TU's result as its two's complement word.
    obj = tmp / 'imdct-oracle.o'
    subprocess.run([*flags, '-fwrapv', '-Wno-pointer-sign', '-c', tmp / 'imdct-oracle.c', '-o', obj], check=True)
    exe = tmp / 'imdct-check'
    subprocess.run([*flags, HERE / 'imdct_probe.c', obj, *[tmp / (e+'.c') for e in entries],
                    '-lm', '-o', exe], check=True)
    return json.loads(subprocess.check_output([exe]))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c', type=Path, default=HERE.parents[2]/'core/.lake/build/bin/nativeC')
    p.add_argument('--compiler-revision')
    p.add_argument('--runtime', type=Path)
    p.add_argument('--upstream', type=Path, default=CACHE/('FFmpeg-'+REVISION))
    p.add_argument('--registered-build', type=Path, help='Pinned FFmpeg build with the fixed MP3 decoder.')
    p.add_argument('--samples', type=Path, help='Directory of MP3 streams and mp3-conformance BIT files.')
    p.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    p.add_argument('--sanitize', action='store_true')
    p.add_argument('--report', type=Path)
    a = p.parse_args()
    if bool(a.registered_build) != bool(a.samples):
        p.error('--registered-build and --samples are used together')
    a.runtime = (a.runtime or a.native_c.resolve().parents[3]/'runtime').resolve()
    entries = ('mp3_imdct36_fixed', 'mp3_imdct12_fixed', 'mp3_imdct_fixed')
    with tempfile.TemporaryDirectory(prefix='vive-mp3-imdct-') as directory:
        tmp = Path(directory)
        (tmp/'imdct-oracle.c').write_text(oracle(a.upstream/'libavcodec'))
        for entry in entries:
            with (tmp/(entry+'.c')).open('wb') as output:
                subprocess.run([a.native_c.resolve(), 'export', HERE/'imdct.vive', entry, 'vive_'+entry],
                               stdout=output, check=True)
        report = {'ffmpeg_revision': REVISION, 'comparison': 'Pinned scalar IMDCT, native 32-bit hybrid and overlap state, strided output.',
                  'synthetic_signed_overflow': 'The C oracle alone uses -fwrapv for arbitrary previous overlap plus a windowed value.',
                  'release': run(a, tmp, entries, False)}
        report['word_layout'] = 'Both byte orders. One long column updates 18 hybrid words, stride-four overlap and stride-32 output; the granule compares all 576 words of each.'
        report['windows'] = 'Eight original FFmpeg 40-word rows initialized from the pinned source and arbitrary full-width rows for the long transform.'
        report['scratch_bytes'] = 72
        if a.compiler_revision:
            report['compiler_revision'] = a.compiler_revision
        if a.sanitize:
            report['asan_ubsan'] = run(a, tmp, entries, True)
            assert report['asan_ubsan'] == report['release']
        if a.registered_build:
            from imdct_registered_check import registered
            report['registered_fixed_scalar'] = registered(a.registered_build.resolve(), a.samples.resolve(), tmp, a.cc, a.runtime)
    if a.report:
        a.report.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report['release']))


if __name__ == '__main__':
    main()
