"""Build the native checked VP8 executable; libwebp and FFmpeg are test-only programs."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from vp8.decoder.build import library as video_library
VP8={'container':('vp8_header',),'file':('vp8_webp_packet',),
     'ivf_vp8':('vp8_ivf_info','vp8_ivf_packet','vp8_ivf_count'),
     'keyframe':('vp8_key_raster',),'alpha':('vp8_alpha_info','vp8_alpha_image','vp8_alpha_restore')}
VP8L={'riff':('webp_info',),'entropy':('webp_entropy_header','webp_meta_count','webp_pixels'),
      'huffman':('webp_bank_info','webp_groups'),'predict':('webp_restore_predict',),
      'transforms':('webp_transform_header','webp_restore_color','webp_restore_palette','webp_expand','webp_rgba')}


def build(out,native,cc,sanitize=False,runtime=None):
    out.mkdir(parents=True,exist_ok=True);units=[]
    flags=['-std=c11','-O3','-I',runtime or ROOT/'core/runtime']
    instrumentation = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer'] if sanitize else []
    flags += instrumentation
    archive = video_library(out/'video', native, cc, runtime or ROOT/'core/runtime', cflags=instrumentation)
    for folder,modules in ((HERE,VP8),(HERE.parent/'webp',VP8L)):
        for module,entries in modules.items():
            for name in entries:
                emitted=out/(name+'.c')
                with emitted.open('wb') as f:
                    subprocess.run([native,'export',folder/(module+'.vive'),name,'vive_'+name],stdout=f,check=True)
                units.append(emitted)
    exe=out/'vive-vp8'
    subprocess.run([cc,*flags,HERE/'tool.c',HERE/'codec.c',HERE/'ivf_tool.c',HERE.parent/'webp/decode.c',*units,archive,'-o',exe],check=True)
    return exe


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True,type=Path)
    p.add_argument('--native-c',type=Path,default=ROOT/'core/.lake/build/bin/nativeC');p.add_argument('--cc',default='cc')
    p.add_argument('--runtime',type=Path,default=ROOT/'core/runtime')
    p.add_argument('--sanitize',action='store_true');a=p.parse_args()
    print(build(a.out.resolve(),a.native_c.resolve(),a.cc,a.sanitize,a.runtime.resolve()))
