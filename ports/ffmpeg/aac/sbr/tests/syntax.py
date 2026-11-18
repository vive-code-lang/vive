"""Compare SBR and PS parsing, band construction, channel allocation and filter banks with FFmpeg 8.1.1."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def check(stock, checked, link, cc):
    here = Path(__file__).resolve().parent
    source = stock / 'src'
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        original = (source / 'libavcodec/aacsbr_template.c').read_text()
        a, b = original.index('static unsigned int read_sbr_header('), original.index('static int array_min_int16(')
        (work / 'stock_header.inc').write_text(original[a:b])
        a = original.index('static av_always_inline void get_bits1_vector(')
        b = original.index('static void read_sbr_extension(', a)
        (work / 'stock_spectral.inc').write_text(original[a:b])
        flags = [cc, '-std=c17', '-O2', '-DHAVE_AV_CONFIG_H', '-I', stock, '-I', source, '-I', work, '-I', link]
        ps = work / 'stock_ps.o'
        subprocess.run([*flags, '-Dff_ps_read_data=stock_ps', '-Dff_ps_init_common=stock_ps_init',
                        '-Dff_k_to_i_34=stock_map34', '-Dff_k_to_i_20=stock_map20',
                        '-c', source / 'libavcodec/aacps_common.c', '-o', ps], check=True)
        for fixed in (0, 1):
            driver = work / 'driver'
            subprocess.run([*flags, f'-DUSE_FIXED={fixed}', here / 'syntax_client.c', ps,
                            checked / 'libavcodec/aacps_common.o', link / 'libvive_aac_sbr.a',
                            stock / 'libavcodec/libavcodec.a', stock / 'libavutil/libavutil.a',
                            '-lm', '-pthread', '-o', driver], check=True)
            subprocess.run([driver], check=True)
            first = original.index('typedef struct ExtChannelElement')
            last = original.index('av_cold void AAC_RENAME(ff_aac_sbr_init)', first)
            start = original.index('static void sbr_turnoff(', last)
            end = original.index('static int qsort_comparison_function_int16(', start)
            channel = original[first:last] + original[start:end]
            channel = channel.replace('sbr_turnoff(', 'stock_off(')
            channel = channel.replace('AAC_RENAME(ff_aac_sbr_ctx_alloc_init)', 'stock_alloc')
            channel = channel.replace('AAC_RENAME(ff_aac_sbr_ctx_close)', 'stock_close')
            (work / 'stock_channel.inc').write_text(channel)
            first = original.index('#ifndef sbr_qmf_analysis')
            end = original.index('void AAC_RENAME(ff_aac_sbr_apply)(', first)
            synthesis = original[first:end]
            for name, alias in [('sbr_qmf_analysis', 'stock_analysis'), ('sbr_qmf_synthesis', 'stock_synthesis'),
                                ('sbr_lf_gen', 'stock_low'), ('sbr_hf_gen', 'stock_high'),
                                ('sbr_x_gen', 'stock_planes'), ('sbr_mapping', 'stock_mapping'),
                                ('sbr_env_estimate', 'stock_estimate'), ('sbr_turnoff', 'stock_off')]:
                synthesis = synthesis.replace(name + '(', alias + '(')
            (work / 'stock_reconstruction.inc').write_text(synthesis)
            subprocess.run([*flags, f'-DUSE_FIXED={fixed}', here / 'reconstruction.c',
                            link / 'libvive_aac_sbr.a', stock / 'libavcodec/libavcodec.a',
                            stock / 'libavutil/libavutil.a', '-lm', '-pthread', '-o', driver], check=True)
            subprocess.run([driver], check=True)
            file = 'aacsbr_fixed.c' if fixed else 'aacsbr.c'
            arithmetic = (source / 'libavcodec' / file).read_text()
            start = 'static const int CONST_LN2' if fixed else 'static void make_bands('
            math = arithmetic[arithmetic.index(start):arithmetic.index('/// Dequantization and stereo decoding')]
            limiter = original[original.index('static int qsort_comparison_function_int16('):
                               original.index('static unsigned int read_sbr_header(')]
            bands = original[original.index('static int array_min_int16('):
                             original.index('static av_always_inline void get_bits1_vector(')]
            (work / 'stock_bands.inc').write_text(math + limiter + bands)
            subprocess.run([*flags, f'-DUSE_FIXED={fixed}', here / 'bands_client.c',
                            link / 'libvive_aac_sbr.a', stock / 'libavutil/libavutil.a',
                            '-lm', '-pthread', '-o', driver], check=True)
            subprocess.run([driver], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('stock', 'checked', 'link'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.link.resolve(), args.cc)
