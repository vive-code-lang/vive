"""Build the original FFmpeg APE decoder changing only its per-callback predictor cursor."""
import shlex
import subprocess
from pathlib import Path


def build(ff,out):
    out.mkdir(parents=True,exist_ok=True)
    filename='src/libavcodec/apedec.c'
    text=(ff/filename).read_text()
    replacements=(('int lcount = count;','int lcount = count;\n    ptrdiff_t position = p_default->buf - p_default->historybuffer;'),
                  ('p->buf = p->historybuffer;\n\n        count = lcount;','p->buf = p->historybuffer + position;\n\n        count = lcount;'),
                  ('p_default->buf = p_default->historybuffer;','p_default->buf = p_default->historybuffer + (p_interim.buf - p_interim.historybuffer);'))
    for old,new in replacements:
        assert text.count(old)==1
        text=text.replace(old,new)
    changed=out/'apedec.c';obj=out/'apedec.o';changed.write_text(text)
    lines=subprocess.check_output(['make','-snW',filename,'V=1','libavcodec/apedec.o'],cwd=ff,text=True).splitlines()
    cmd,=[shlex.split(s) for s in lines if ' -c -o libavcodec/apedec.o ' in s]
    cmd[1:1]=['-I'+str((ff/'src/libavcodec').resolve())];cmd[cmd.index('-o')+1]=str(obj);cmd[cmd.index(filename)]=str(changed);cmd[cmd.index('-MF')+1]=str(out/'apedec.d');subprocess.run(cmd,cwd=ff,check=True)
    lines=subprocess.check_output(['make','-snW','libavcodec/libavcodec.a','V=1','ffmpeg_g'],cwd=ff,text=True).splitlines();cmd,=[shlex.split(s) for s in lines if ' -o ffmpeg_g ' in s];cmd[cmd.index('-o')+1]=str(out/'ffmpeg');cmd.insert(cmd.index('-o')+2,str(obj));subprocess.run(cmd,cwd=ff,check=True)
    return obj,out/'ffmpeg'
