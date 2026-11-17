"""Compare protected CRCs and padded MPEG Huffman reads with native FFmpeg primitives."""
import argparse
from pathlib import Path
import shlex
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]/'core'


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock', type=Path, required=True, help='configured FFmpeg 8.1.1 build with MPEG audio')
    p.add_argument('--work', type=Path, required=True)
    p.add_argument('--cc', default='cc')
    p.add_argument('--sanitize', action='store_true')
    p.add_argument('--native', type=Path, default=CORE/'.lake/build/bin/nativeC')
    a = p.parse_args();work=a.work.resolve();work.mkdir(exist_ok=True,parents=True)
    stock=a.stock.resolve();cfg=dict(line.split('=',1) for line in (stock/'ffbuild/config.mak').read_text().splitlines()
                                     if line.startswith(('LDFLAGS=','EXTRALIBS-')))
    cases = [('crc_check', [(HERE/'crc.vive',['mpa_protected_crc']), (HERE.parent/'flac_framing.vive',['flac_crc8','flac_crc16'])], ['avutil']),
             ('padded_check', [(HERE/'huffman_try.vive',['mp3_huff_padded'])], ['avcodec','avutil'])]
    for name, modules, libraries in cases:
        sources = []
        for source, roots in modules:
            args = [item for root in roots for item in (root, 'vive_'+root)]
            subprocess.run([a.native,'export-many',source,work,*args],check=True)
            sources.extend(work/('vive_'+root+'.c') for root in roots)
        flags = [x for x in shlex.split(cfg['LDFLAGS']) if x.startswith('-L')]
        flags += [x for lib in libraries for x in shlex.split(cfg['EXTRALIBS-'+lib])]
        san = ['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if a.sanitize else []
        exe = work/name
        subprocess.run([a.cc,'-std=c11','-O2',*san,'-I',stock,'-I',stock/'src','-I',CORE/'runtime',
                        HERE/(name+'.c'), *sources, *(stock/f'lib{k}/lib{k}.a' for k in libraries), *flags,'-o',exe],check=True)
        subprocess.run([exe],check=True)


if __name__ == '__main__':
    main()
