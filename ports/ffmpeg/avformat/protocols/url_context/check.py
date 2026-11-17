"""Compare the real URLContext public APIs, callbacks and whole-file FFmpeg operations."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import capture, observer, verify_callbacks
from avformat.protocols.url_context.build import ROOTS


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build',type=Path)
    parser.add_argument('--cc',default=os.environ.get('CC','clang'))
    args=parser.parse_args()
    b=args.build.resolve()
    verify_callbacks(b,{'avio':ROOTS})
    subprocess.run([sys.executable,HERE/'check_client.py',b,'--cc',args.cc],check=True)
    with tempfile.TemporaryDirectory() as temp:
        t=Path(temp)
        results=[]
        pcm=bytes((i*59+3)%256 for i in range(16384))
        source=t/'input.bin'
        source.write_bytes(pcm)
        for mode in ('stock','vive'):
            build=b/mode
            exe=observer(build,t/mode,b/'link',args.cc,HERE/'observe.c')
            code,out,err=capture([exe],timeout=25)
            assert code==0,(mode,code,err[-1000:])
            dest=t/(mode+'.bin')
            ff=['-nostdin','-v','error','-f','data','-i',str(source),
                '-map','0:0','-c','copy','-f','data',str(dest)]
            cli=capture([build/'ffmpeg',*ff],timeout=12)
            assert cli[0]==0 and dest.read_bytes()==pcm,(mode,cli)
            probe=capture([build/'ffprobe','-v','error','-f','data',
                           '-show_entries','packet=pts,size','-of','compact',str(source)],timeout=10)
            assert probe[0]==0 and b'size=' in probe[1],(mode,probe)
            results.append((out.splitlines(),cli[0],probe))
        left,right=results
        assert len(left[0])==len(right[0])
        for i,(a,c) in enumerate(zip(left[0],right[0])):
            assert a==c,(i,a,c)
        assert left[1:]==right[1:]
        print(f'{len(left[0])} protocol resolution/allocation, connect, partial and nonblocking transfer, '
              f'interrupt, timeout and seek records agreed. Both FFmpeg streams copied {len(pcm)} bytes, '
              'and FFprobe packet records matched.')


if __name__=='__main__':
    main()
