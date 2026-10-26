"""Build the standalone checked lossless WebP command without a native codec library."""
import argparse
from pathlib import Path
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]


def build(out,native,cc='cc',sanitize=False):
    out.mkdir(parents=True,exist_ok=True)
    units=[]
    exports={'riff':('webp_info',),'encode':('webp_plan','webp_encode'),
             'entropy':('webp_entropy_header','webp_meta_count','webp_pixels'),
             'huffman':('webp_bank_info','webp_groups'),
             'transforms':('webp_transform_header','webp_restore_color','webp_restore_palette','webp_expand','webp_rgba'),
             'predict':('webp_restore_predict',),'output':('webp_frame_size','webp_output_plan','webp_output_pixels')}
    for mod,names in exports.items():
        for name in names:
            unit=out/(name+'.c')
            with unit.open('wb') as f:
                subprocess.run([native,'export',HERE/(mod+'.vive'),name,'vive_'+name],stdout=f,check=True)
            units.append(unit)
    flags=['-std=c11','-O3','-I',ROOT/'core/runtime']
    if sanitize: flags+=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']
    exe=out/'vive-webp'
    subprocess.run([cc,*flags,HERE/'tool.c',HERE/'decode.c',HERE/'output.c',*units,'-o',exe],check=True)
    return exe


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--native-c',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    p.add_argument('--cc',default='cc');p.add_argument('--sanitize',action='store_true')
    args=p.parse_args();print(build(args.out.resolve(),args.native_c.resolve(),args.cc,args.sanitize))
