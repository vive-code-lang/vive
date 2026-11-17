"""Compare URL resolution and components, including the original FFmpeg URL FATE test."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import capture,observer,verify_callbacks
from avformat.protocols.uri.build import ROOTS


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('build',type=Path)
    p.add_argument('--cc',default=os.environ.get('CC','clang'));a=p.parse_args();root=a.build.resolve()
    verify_callbacks(root,{'url':ROOTS})
    with tempfile.TemporaryDirectory() as t:
        status={}
        for mode in ('stock','vive'):
            b=root/mode;exe=observer(b,Path(t)/mode,root/'link',a.cc,HERE/'observe.c')
            result=capture([exe,'matrix'],timeout=12);assert result[0]==0,(mode,result[0],result[2])
            cuts=capture([exe,'prefix' if mode=='stock' else 'bounded'],timeout=5)
            assert cuts[0]==0,(mode,cuts[0],cuts[2])
            if mode=='vive':
                guard=capture([exe,'page'],timeout=5)
                assert guard[0]==0,(guard[0],guard[2])
            fate=subprocess.run(['make','fate-url'],cwd=b,capture_output=True,text=True)
            assert fate.returncode==0,(mode,fate.stdout[-1000:],fate.stderr[-1000:])
            status[mode]=(result[1].splitlines(),cuts[1].splitlines())
        for x,y in zip(status['stock'],status['vive']):
            assert len(x)==len(y)
            for i,(reference,got) in enumerate(zip(x,y)):
                assert reference==got,(i,reference,got)
        print(f'{len(status["stock"][0])} URL component/resolve/join rows and {len(status["stock"][1])} bounded prefixes matched the native reference. In-place paths, DOS mode, variadic formatting, tiny outputs, guarded non-NUL spans and the original fate-url passed.')
if __name__=='__main__':main()
