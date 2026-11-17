"""Compare registered Blu-ray URLs against libbluray on an authored disc."""
import argparse
import os
from pathlib import Path
import shlex
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import capture,observer,verify_callbacks
from avformat.protocols.bluray.build import ROOTS


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('build',type=Path)
    p.add_argument('--disc',required=True,type=Path,help='disc.py output')
    p.add_argument('--cc',default=os.environ.get('CC','clang'));args=p.parse_args()
    root=args.build.resolve();disc=args.disc.resolve();verify_callbacks(root,{'bluray':ROOTS})
    env=dict(os.environ,BD_DEBUG_MASK='0')
    with tempfile.TemporaryDirectory() as temp:
        d=Path(temp);both=[]
        for mode in ('stock','vive'):
            target=root/mode
            cfg=dict(line.split('=',1) for line in (target/'ffbuild/config.mak').read_text().splitlines() if '=' in line)
            headers=[x for x in shlex.split(cfg['CFLAGS']) if x.startswith('-I/')]
            exe=observer(target,d/mode,root/'link',args.cc,HERE/'observer.c',cflags=headers)
            r,out,err=capture([exe,'titles',disc],env=env,timeout=10);assert r==0,(r,err)
            titles=[tuple(map(int,l.split())) for l in out.decode().splitlines()]
            assert len(titles)==2 and all(row[2]>1 for row in titles),titles
            longest=max(titles,key=lambda row:row[1])[0]
            rows=[]
            for dest,n,chapter,angle in [(disc,-1,1,0),(disc,0,2,0),(disc,7,3,0),(disc,7,255,1),
                                        (disc,99999,1,0),(d,0,1,0),(d/'absent',-1,1,0)]:
                ret=capture([exe,'trace',dest,str(n),str(chapter),str(angle)],env=env,timeout=10)
                assert ret[0]==0,ret
                if n==99999 or dest!=disc:assert b'open -' in ret[1],ret
                else:assert f'playlist {longest if n<0 else n} '.encode() in ret[1],ret
                rows.append(ret[:2])
            for n in (0,7):
                raw=capture([exe,'raw',disc,str(n)],env=env,timeout=15)
                assert raw[0]==0 and len(raw[1])>192*100,(raw[0],len(raw[1]),raw[2])
                cli=capture([target/'ffmpeg','-nostdin','-v','quiet','-f','data','-playlist',str(n),
                             '-i','bluray:'+str(disc),'-map','0','-c','copy','-f','data','pipe:1'],env=env,timeout=15)
                assert cli[0]==0 and cli[1]==raw[1],(n,cli[0],len(cli[1]),len(raw[1]),cli[2])
                rows.append((cli[0],len(cli[1])))
                if mode=='vive':
                    rc,out,err=capture([exe,'relative',disc,str(n)],env=env,timeout=10)
                    assert rc==0 and b'before_start -' in out,(rc,out,err)
            both.append(rows)
        assert both[0]==both[1],both
        print('Two authored Blu-ray playlists matched stock title selection, chapters, failed opens, and full FFmpeg copies against libbluray. Both corrected relative seek origins matched the native cursor.')
if __name__=='__main__':main()
