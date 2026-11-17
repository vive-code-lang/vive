"""Build native MPEG IMDCT block callbacks under the FFmpeg floating environment."""
from pathlib import Path
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
ENTRIES=('mpa_blocks_fixed','mpa_blocks_float')

def objects(out,native,cc,runtime,*,emitted=None,flags=()):
    include=out/'include'
    include.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(HERE/'blocks.h',include/'vive_mpa_blocks.h')
    generated=emitted or out/'imdct_blocks'
    generated.mkdir(exist_ok=True)
    arithmetic=HERE.parent/'float'
    std=runtime.parent/'std'
    units=[]
    for kind in ('fixed','float'):
        source=generated/(kind+'.c')
        if not emitted:
            grants=['--use-module',arithmetic/'arithmetic.vive',arithmetic/'host_arithmetic.vive',
                    '--trust-foreign-module',arithmetic/'host_arithmetic.vive', '--trust-foreign-module',std/'ambient_f32.vive'] if kind=='float' else []
            with source.open('wb') as f:
                subprocess.run([native,'export',HERE/'blocks.vive','mpa_blocks_'+kind,'vive_mpa_blocks_'+kind,
                                *grants],stdout=f,check=True)
        obj=out/('mpa_blocks_'+kind+'.o')
        subprocess.run([cc,'-std=c11','-O3','-fPIC','-fno-fast-math','-frounding-math','-ffp-contract=off',
                        *flags,'-I',runtime,'-c',source,'-o',obj],check=True)
        units.append(obj)
    return units
