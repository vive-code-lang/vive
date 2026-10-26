"""Prepare both pinned workload sources and rerun the resource binding controls."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TOOLS = HERE/'replay-tools'
COMPILER = '7e197016083eb22b794435c5b4e8b0676f7a4a2e'
TRANSCODE = 'ec916ed56dcd8faad5920516d78eea90596f03a7'
REMUX = ['d08ce8e508cfd9a633b548417531835abe648a08', '74636dab173f0f99b17c879a3445967cecf1b11b']


def snapshots(repo,work,remux):
    for name, ref, files in [('transcode',TRANSCODE,['driver.vive','media.vive','custody_check.py']),
                             ('remux',remux,['driver.vive','mux.vive','check.py','custody_check.py','host.c','host.h','command.c'])]:
        dst=work/name/'base'
        dst.mkdir(parents=True,exist_ok=True)
        for f in files:
            (dst/f).write_bytes(subprocess.check_output(['git','-C',repo,'show',f'{ref}:ports/ffmpeg/{name}/{f}']))


def run(args):
    root,work=(args.repo.resolve(),args.work.resolve())
    tool=args.native_c.resolve().parent.parent
    env={**os.environ,'VIVE_STUDY_REPO':str(root),'VIVE_STUDY_BUILD':str(tool),'VIVE_STUDY_COMPILER':COMPILER,
         'VIVE_STUDY_LEAN':str(args.lean.resolve()),'VIVE_STUDY_TEMPLATE_RECEIPT':str(work/'template-controls.json')}
    if args.stock:
        env['VIVE_STUDY_STOCK']=str(args.stock.resolve())
    for dest,remux in zip([work,work/'current-source'],REMUX):
        snapshots(root,dest,remux)
        active={**env,'VIVE_STUDY_PATH':str(dest)}
        subprocess.run([sys.executable,'-B',TOOLS/'study.py'],env=active,check=True)
        if args.stock:
            subprocess.run([sys.executable,'-B',TOOLS/'real.py'],env=active,check=True)
    active={**env,'VIVE_STUDY_PATH':str(work)}
    subprocess.run([sys.executable,'-B',TOOLS/'library_controls.py'],env=active,check=True)
    subprocess.run([sys.executable,'-B',HERE/'check_forms.py'],env=active,check=True)


if __name__=='__main__':
    main=argparse.ArgumentParser(description=__doc__)
    main.add_argument('--repo',type=Path,default=Path.cwd())
    main.add_argument('--work',type=Path,required=True)
    main.add_argument('--native-c',type=Path,required=True,help='nativeC alongside vive from declared compiler')
    main.add_argument('--lean',type=Path,required=True)
    main.add_argument('--stock',type=Path,help='pinned FFmpeg 8.1.1 static build for real media campaign')
    run(main.parse_args())
