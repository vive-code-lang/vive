# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Stage the original R20 registered filter, its resident client and its Core dependencies."""
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE/'controls/extractplanes-r20'
R20 = '918b011b5e1ef1bf6af0a68b384463524dcb675a'
ALTERNATE = '62db59ed3580c287aa6b888eeed8c669d8544b51'
FLAGS = [
    '--disable-everything','--disable-autodetect','--disable-network','--disable-doc','--disable-debug',
    '--disable-ffplay','--enable-ffmpeg','--enable-ffprobe','--enable-protocol=file,pipe,md5',
    '--enable-demuxer=rawvideo,nut,image2,h264','--enable-muxer=rawvideo,nut,framecrc,crc',
    '--enable-encoder=rawvideo,ffv1,pcm_s16le,mpeg2video','--enable-decoder=rawvideo,ffv1,pgmyuv,h264,mpeg2video',
    '--enable-parser=h264,mpegvideo','--enable-filter=crop,vflip,scale,format,null,copy,showinfo,sendcmd,drawbox,scdet',
    '--enable-zlib','--enable-demuxer=image_tiff_pipe,image_psd_pipe,avi','--enable-decoder=tiff,psd,utvideo,magicyuv',
    '--enable-filter=extractplanes,alphaextract,alphamerge,split,nullsink',
]


def stage(repo, output, public):
    shutil.copytree(SOURCE/'ports', output/'ports',dirs_exist_ok=True)
    selected=json.loads((SOURCE/'stdlib.json').read_text())
    for revision, files in selected.items():
        for file in files:
            target=output/file;target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(subprocess.check_output(['git','-C',repo,'show',revision+':'+file]))
    for delta in (SOURCE/'stdlib.patch',SOURCE/'resident-components.patch'):
        if delta.exists():
            subprocess.run(['patch','-s','-p1','-i',delta],cwd=output,check=True)


def provider(source, core, cc, output):
    port=source/'ports/ffmpeg/avfilter/extractplanes'
    output.mkdir(parents=True,exist_ok=True)
    for header in ('extractplanes_adapter.h','vive_extractplanes.h'):
        shutil.copyfile(port/header,output/header)
    shutil.copyfile(port.parent/'planes/vive_filter_planes.h',output/'vive_filter_planes.h')
    sys.path.insert(0,str(source/'ports/ffmpeg'))
    from avutil.local_exports import archive_exports
    formats, control, frame, rows = [port/n for n in ('formats.vive','control.vive','frame.vive','rows.vive')]
    native=core/'.lake/build/bin/nativeC'
    archive=archive_exports(output,native,core/'runtime',cc,'vive_extractplanes.h','libvive_extractplanes.a',[
        (formats,['extract_query','extract_init','extract_input'],(formats,)),
        (control,['extract_dimensions'],()),(frame,['extract_activate'],(frame,)),
        (rows,['extract_planar','extract_packed'],()),
    ])
    bounds=output/'extract_rows_within.c'
    with bounds.open('wb') as stream:
        subprocess.run([native,'export',source/'core/std/strided_range.vive','byte_rows_within',
                        'vive_extract_rows_within'],stdout=stream,check=True)
    obj=bounds.with_suffix('.o')
    subprocess.run([cc,'-std=c11','-O2','-fPIC','-I',core/'runtime','-c',bounds,'-o',obj],check=True)
    subprocess.run(['ar','rcs',archive,obj],check=True)
    return archive
