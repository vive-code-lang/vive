"""Compare real buffered AVIO files and sparse URLProtocol function tables."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import observer,verify_callbacks


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('build',type=Path);p.add_argument('--cc',default='clang')
    args=p.parse_args();build=args.build.resolve()
    names=('fdopen','open','close','accept','handshake','path','dir_open','dir_read','dir_close','file')
    verify_callbacks(build,{'avio':['url_client_'+n for n in names]})
    with tempfile.TemporaryDirectory() as temp:
        tmp=Path(temp);records=[]
        for mode in ('stock','vive'):
            work=tmp/(mode+'-files');work.mkdir()
            exe=observer(build/mode,tmp/mode,build/'link',args.cc,HERE/'observe_client.c')
            result=subprocess.run([exe,work],capture_output=True,timeout=10)
            assert result.returncode==0 and not result.stderr,(mode,result)
            records.append(result.stdout)
        assert records[0]==records[1],records
        assert b'entry beta\n' in records[0] and b'closedir 0\n' in records[0]
        assert b'hs 0 1\n' in records[0] and b'files 11 2 3 17\n' in records[0]
        print('Buffered ownership, direct I/O and seek flags, flush/close errors, paths, directories, file handles, acceptance, handshake and interrupt behavior matched stock.')


if __name__=='__main__': main()
