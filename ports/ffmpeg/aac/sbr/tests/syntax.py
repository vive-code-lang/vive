"""Compare SBR headers and PS reader state, byte cursor and refusal diagnostics with FFmpeg 8.1.1."""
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


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('stock', 'checked', 'link'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.link.resolve(), args.cc)
