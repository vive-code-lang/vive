"""Build the checked HTML subtitle service with the same compiler as libavcodec."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent


def library(out, native, cc, runtime, flags=(), source=HERE):
    out.mkdir(parents=True, exist_ok=True)
    for h in ('html_subtitles.h', 'html_service.h'):
        shutil.copyfile(source/h, out/h)
    objects = []
    for module, name in [('font', 'html_restore'), ('convert', 'html_convert')]:
        trust = ['--trust-foreign-module', source/'font.vive']
        if module == 'convert':
            trust += ['--trust-foreign-module', source/'convert.vive']
        subprocess.run([native, 'export-many', source/(module+'.vive'), out,
                        name, 'vive_'+name, *trust], check=True)
        obj = out/(name+'.o')
        subprocess.run([cc, '-O3', '-fPIC', '-std=c11', '-I', runtime,
                        '-include', out/'html_subtitles.h', *flags,
                        '-c', out/('vive_'+name+'.c'), '-o', obj], check=True)
        objects.append(obj)
    archive = out/'libvive_html_subtitles.a'
    subprocess.run(['ar', 'rcs', archive, *objects], check=True)
    return archive
