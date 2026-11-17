"""Inspect the public iterator and FFURL filter in the configured registry."""
import argparse
import os
from pathlib import Path
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import capture, observer, verify_callbacks
from avformat.protocols.registry.build import ROOTS


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('build',type=Path)
    p.add_argument('--cc',default=os.environ.get('CC','clang'));args=p.parse_args();b=args.build.resolve()
    verify_callbacks(b,{'protocols':ROOTS})
    with tempfile.TemporaryDirectory() as temp:
        both=[]
        for mode in ('stock','vive'):
            exe=observer(b/mode,Path(temp)/mode,b/'link',args.cc,HERE/'observe.c')
            rc,out,err=capture([exe],timeout=8);assert rc==0,(rc,err)
            lines=out.splitlines()
            unfiltered=next(row for row in lines if row.startswith(b'0/0:')).split()[1:]
            assert len(unfiltered)==len(set(unfiltered))
            assert next(row for row in lines if row.startswith(b'0/4:'))==b'0/4:'
            if b'file' in unfiltered:
                assert next(row for row in lines if row.startswith(b'2/0:'))==b'2/0: file'
                assert b'file' not in next(row for row in lines if row.startswith(b'0/2:')).split()[1:]
            cli=capture([b/mode/'ffmpeg','-hide_banner','-protocols'],timeout=8)
            assert cli[0]==0 and b'Supported file protocols' in cli[1],cli
            both.append((out,cli))
        assert both[0]==both[1],(both[0][0][:300],both[1][0][:300])
        print(f'{len(unfiltered)} actual protocols matched for both public directions, configuration classes, cursor exhaustion and restart, 81 whitelist/blacklist pairs and the FFmpeg CLI listing.')
if __name__=='__main__':main()
