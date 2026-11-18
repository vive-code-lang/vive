"""Wire fixtures and complete public AVCodec responses for packed-image differential tests."""
from dataclasses import dataclass
from pathlib import Path
import shlex
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'upstream'))

REQUEST, RESULT = struct.Struct('=6I'), struct.Struct('=9i')


@dataclass
class Case:
    name: str
    mode: int
    width: int
    height: int
    data: bytes
    bits: int = 0
    flags: int = 0
    success: bool = True
    undefined: tuple = ()

    def wire(self):
        return REQUEST.pack(self.mode, self.bits, self.width, self.height, self.flags, len(self.data)) + self.data


def build_probe(build, out, source_unit, extra=()):
    if (build / 'ffprobe').is_file():
        from avclient import client_link
        cmd = client_link(build)
        cmd[cmd.index('-o')+1] = str(out)
        cmd[1:1] = ['-O2','-I',str(build),'-I',str(build/'src'),str(source_unit),*map(str,extra)]
        subprocess.run(cmd,cwd=build,check=True)
        return
    lines = (build / 'ffbuild/config.mak').read_text().splitlines()
    config = dict(line.split('=', 1) for line in lines if '=' in line and ':=' not in line)
    source = Path(config['SRC_PATH'])
    libs = [build / 'libavcodec/libavcodec.a', build / 'libavutil/libavutil.a']
    subprocess.run([*shlex.split(config['CC']), '-O2', '-I', str(build), '-I', str(source),
                    source_unit, *extra, *libs, *shlex.split(config['LDFLAGS']),
                    *shlex.split(config['EXTRALIBS-avcodec']), *shlex.split(config['EXTRALIBS-avutil']),
                    '-o', out], check=True, cwd=build)


def results(binary, data):
    output = subprocess.run([binary], input=data, stdout=subprocess.PIPE, check=True).stdout
    at = 0
    while at < len(output):
        result = RESULT.unpack_from(output, at)
        at += RESULT.size
        messages = output[at:at + result[-2]]
        at += result[-2]
        yield result[:-2] + (messages, result[-1]), output[at:at + result[-1]]
        at += result[-1]


