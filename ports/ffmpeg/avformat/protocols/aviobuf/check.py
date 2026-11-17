"""Compare FFmpeg public buffered AVIO against the same callback device."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import observer,verify_callbacks
from avformat.protocols.aviobuf.build import ROOTS


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('build',type=Path)
    p.add_argument('--delivery',choices=('external','co-compiled'),default='external')
    p.add_argument('--cc',default=os.environ.get('CC','clang'))
    a=p.parse_args();b=a.build.resolve()
    if a.delivery == 'external':
        verify_callbacks(b, {'aviobuf': ROOTS})
    else:
        from upstream.provider_delivery import dependencies, qualify
        unit = 'libavformat/aviobuf'
        inputs = dependencies(b / 'vive', unit)
        checked = next(path for path in inputs if path.name == 'checked.h' and path.parent.name == 'buffer_io_exports')
        exports = {'vive_' + name: name for name in ROOTS}
        entry = {'caller': unit, 'checked': str(checked), 'adapter': str(checked.parent.parent / 'buffer_io.h'),
                 'modules': [{'exports': exports}]}
        qualify(b / 'vive', {unit: set(exports)}, [{'co_compiled': [entry]}])
    wire=bytes(range(256))*300+b'partial end'
    with tempfile.TemporaryDirectory() as name:
        d=Path(name);rows=[];info=[]
        for mode in ('stock','vive'):
            target=b/mode
            exe=observer(target,d/mode,b/'link',a.cc,HERE/'observer.c')
            rows.append(subprocess.check_output([exe],timeout=45).splitlines())
            media=d/(mode+'.data')
            subprocess.run([target/'ffmpeg','-v','error','-f','data','-i','pipe:0','-map','0','-c','copy','-f','data',media],
                           input=wire,check=True,timeout=20)
            assert media.read_bytes()==wire
            info.append(subprocess.check_output([target/'ffprobe','-v','error','-f','data','-count_packets',
                            '-show_entries','stream=codec_type,nb_read_packets','-of','compact',media],timeout=20))
        assert len(rows[0])==len(rows[1]),(len(rows[0]),len(rows[1]))
        for i,(s,v) in enumerate(zip(*rows)):assert s==v,(i,s,v)
        assert info[0]==info[1] and b'data' in info[0],info
        print(f'{len(rows[0])} AVIO callback, state and byte observations matched; full FFmpeg pipe-to-file and FFprobe packet counts matched.')


if __name__=='__main__': main()
