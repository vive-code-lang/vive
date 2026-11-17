"""Compare registered CRI AHX frames and container sample rates with ordinary MP2."""
import argparse
import json
from pathlib import Path
import struct
import subprocess


def fixtures(stock, work):
    # The AHX BSF restores stripped packet bytes as zeroes up to 1,044 bytes.
    # A 160 kb/s, 22.05 kHz MPEG-2 mono Layer II frame has that unpadded size.
    pcm = bytearray()
    for i in range(1152 * 20):
        y = (i*957 + (i*i >> 4)) & 65535
        pcm.extend(struct.pack('<h', y-32768 if i//1152 % 4 else 0))
    mpa = subprocess.check_output([stock,'-v','error','-f','s16le','-ar','22050','-ac','1','-i','pipe:0',
                                   '-c:a','mp2fixed','-b:a','160k','-f','mp2','pipe:1'],input=pcm)
    marker = (int.from_bytes(mpa[:4], 'big') & ~(1 << 9)).to_bytes(4, 'big')
    body, regular, at, n = bytearray(), bytearray(), 0, 0
    while at < len(mpa):
        header = int.from_bytes(mpa[at:at+4], 'big')
        assert (header & ~(1 << 9)).to_bytes(4, 'big') == marker
        size = 1044 + ((header >> 9) & 1)
        assert at + size <= len(mpa)
        # An empty allocation frame needs no coded sample bytes. Others use
        # the actual stock encoder payload, including any nonzero last byte.
        payload = (bytes(9 + n) if n % 4 == 0 else mpa[at+4:at+1044].rstrip(b'\0'))
        assert marker not in payload
        frame = marker + payload
        body.extend(frame);regular.extend(frame.ljust(1044,b'\0'));at+=size;n+=1
    assert n == 20
    (work/'variable.ahx-body').write_bytes(body)
    (work/'restored.mp2').write_bytes(regular)
    outputs = []
    for rate in (11025, 22050, 32000, 44100):
        header = bytearray(36)
        header[:4] = struct.pack('>HH', 0x8000, 32)
        header[4],header[7] = 16,1
        header[8:16] = struct.pack('>II', rate, n*1152)
        header[18] = 6
        header[-6:] = b'(c)CRI'
        path = work/f'coded-22050-declared-{rate}.ahx';path.write_bytes(header + body);outputs.append((rate,path))
    return outputs


def grade(stock, checked, work):
    work.mkdir(parents=True,exist_ok=True)
    cases=fixtures(stock,work)
    def decode(exe, codec, fmt, path, pipe):
        return subprocess.run([exe,'-v','error','-f',fmt,'-c:a',codec,'-i','pipe:0' if pipe else path,
                               '-map','0:a','-f','f32le','pipe:1'],input=path.read_bytes() if pipe else None,
                               capture_output=True)
    expected=decode(stock,'mp2float','mp3',work/'restored.mp2',False)
    assert expected.returncode==0 and any(expected.stdout)
    bytes_seen=packets=0
    for rate,path in cases:
        for pipe in (False,True):
            outputs=[decode(exe,'ahx','adx',path,pipe) for exe in (stock,checked)]
            assert all(x.returncode==0 and x.stdout==expected.stdout for x in outputs), (path.name,pipe,[(x.returncode,len(x.stdout),x.stderr[-160:]) for x in outputs],len(expected.stdout))
            probes=[subprocess.check_output([exe.with_name('ffprobe'),'-v','error','-f','adx','-show_entries',
                    'stream=codec_name,sample_rate,channels,time_base:packet=size,pos,duration,pts','-of','json',
                    '-i','pipe:0' if pipe else path],input=path.read_bytes() if pipe else None) for exe in (stock,checked)]
            assert probes[0]==probes[1];info=json.loads(probes[0]);stream=info['streams'][0]
            assert stream['codec_name']=='ahx' and int(stream['sample_rate'])==rate and stream['channels']==1
            assert len(info['packets'])==20
            bytes_seen+=len(outputs[0].stdout);packets+=len(info['packets'])
    print(f'{len(cases)*2} AHX file/pipe decodes, {packets} parsed packets, {bytes_seen} PCM bytes, 4 container rates')


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('stock','checked','work'):p.add_argument('--'+k,type=Path,required=True)
    a=p.parse_args();grade(a.stock.resolve(),a.checked.resolve(),a.work.resolve())
