"""Compare native MPEG demux probes, packets and timestamp searches with pinned stock."""
import argparse
from pathlib import Path
import re
import shlex
import subprocess

HERE = Path(__file__).resolve().parent


def client(build, exe, cc, extra=()):
    config = dict(line.split('=', 1) for line in (build/'ffbuild/config.mak').read_text().splitlines()
                  if line.startswith(('EXTRALIBS-', 'LDFLAGS=')))
    libs = ['avformat', 'avcodec'] + (['swresample'] if (build/'libswresample/libswresample.a').is_file() else []) + ['avutil']
    flags = [word for name in libs for word in shlex.split(config['EXTRALIBS-' + name])]
    paths = [word for word in shlex.split(config['LDFLAGS']) if word.startswith('-L')]
    subprocess.run([cc, '-O2', *paths, '-I', build, '-I', build/'src', HERE/'check.c', *extra,
                    *(build/f'lib{k}/lib{k}.a' for k in libs), *flags, '-o', exe], check=True)


def grade(stock, checked, original, candidate, samples, work):
    scores = [subprocess.check_output([exe]) for exe in (original, candidate)]
    assert scores[0] == scores[1] and set(scores[0].split()) >= {b'0', b'1', b'12', b'25', b'50', b'51'}
    corpus = sorted(samples.glob('mpeg*.mp3'))
    assert len(corpus) >= 7
    base = (samples/'mpeg1-joint-crc.mp3').read_bytes()
    for key, data in [('junk', b'unsynced data'*41+base), ('short', base[:35]), ('empty', b''),
                      ('tags', base+b'TAG'+bytes(125)), ('cut', base[:-47]), ('large-prefix', bytes(65535)+base)]:
        path = work/(key+'.mp3'); path.write_bytes(data);corpus.append(path)
    cases = seeks = payloads = 0
    for path in corpus:
        args = ['-v', 'error', '-show_packets', '-show_streams', '-show_format', '-show_data', '-of', 'compact']
        for force, pipe in [(True, False), (False, False), (True, True)]:
            target = 'pipe:0' if pipe else path
            opt = ['-f', 'mp3'] if force else []
            runs = [subprocess.run([exe,*args,*opt,target], input=path.read_bytes() if pipe else None,
                                   capture_output=True) for exe in (stock, checked)]
            a,b = runs
            clean = lambda e: re.sub(rb'0x[0-9a-f]+', b'PTR', e)
            assert (a.returncode,a.stdout,clean(a.stderr)) == (b.returncode,b.stdout,clean(b.stderr)), (path.name,force,pipe,a.stderr[-300:],b.stderr[-300:])
            cases += 1
        if path.parent == samples:
            for fast,toc in ((0,0),(1,0),(0,1),(1,1)):
                traces = []
                for exe in original,candidate:
                    data = work/'seek-packets.bin'; data.write_bytes(b'')
                    out = subprocess.check_output([exe,path,str(fast),str(toc),data]); traces.append((out,data.read_bytes()))
                assert traces[0] == traces[1], (path.name, fast, toc)
                assert traces[0][0].count(b'seek ') == 10
                seeks += 10;payloads += len(traces[0][1])
    print(f'{len(scores[0].splitlines())} probe scores, {cases} public file/pipe reads, {seeks} timestamp seeks and {payloads} seek packet bytes')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('stock','checked','samples','work'): parser.add_argument('--'+name, type=Path, required=True)
    parser.add_argument('--cc', default='cc')
    a=parser.parse_args();a.work.mkdir(parents=True,exist_ok=True)
    for name in 'stock','checked': client(getattr(a,name).resolve(),a.work/name,a.cc)
    grade(a.stock/'ffprobe',a.checked/'ffprobe',a.work/'stock',a.work/'checked',a.samples,a.work)
