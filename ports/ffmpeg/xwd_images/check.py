#!/usr/bin/env python3
"""Decode original X.org screens and compare registered XWD encoding and stream input."""
import argparse
import re
from pathlib import Path
import struct
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
STUDY = HERE.parents[2] / 'benchmarks/studies/ffmpeg/reservation_products/images/xwd'


def transcode(exe, data, source, codec, count):
    return subprocess.run([exe, '-nostdin', '-v', 'error', *source, '-i', 'pipe:0', '-frames:v', str(count),
                           '-threads:v', '1', '-flags', '+bitexact', '-c:v', codec,
                           '-f', 'rawvideo' if codec == 'rawvideo' else 'image2pipe', 'pipe:1'],
                          input=data, stdout=subprocess.PIPE, check=True).stdout


def xwd(size):
    return ['-f','image2pipe','-c:v','xwd','-frame_size',str(size)]


def header(packet):
    return struct.unpack_from('>25I', packet)


def pixels_only(packet):
    fields = header(packet)
    start = fields[0] + 12 * fields[19]
    width, height, bpp, pitch = fields[4], fields[5], fields[11], fields[12]
    active = (width * bpp + 7) // 8
    rows = [packet[start + y * pitch:start + (y + 1) * pitch] for y in range(height)]
    return packet[:start], b''.join(row[:active] for row in rows), b''.join(row[active:] for row in rows)


def fields(packet, **changes):
    names = dict(length=0,version=1,layout=2,xoffset=6,order=7,unit=8,bitorder=9,pad=10,pitch=12,colors=19)
    value = bytearray(packet)
    for name, v in changes.items():
        struct.pack_into('>I', value, names[name] * 4, v)
    return bytes(value)


def formats(stock, vive):
    widths = {'monow':1, 'gray':8, 'pal8':8, 'rgb8':8, 'bgr8':8, 'rgb4_byte':8, 'bgr4_byte':8,
              **{fmt+endian:16 for fmt in ('rgb555','bgr555','rgb565','bgr565') for endian in ('le','be')},
              'rgb24':24, 'bgr24':24, **{fmt:32 for fmt in ('bgra','argb','rgba','abgr')}}
    for fmt, bits in widths.items():
        w, h = 21, 3
        size = ((w * bits + 7) // 8) * h
        data = bytes((19 + i * 7) & 255 for i in range(size))
        if fmt == 'pal8':
            data += b''.join(struct.pack('=I', 0xff000000 | i * 65793) for i in range(256))
        raw = ['-f','rawvideo','-pixel_format',fmt,'-video_size',f'{w}x{h}']
        reference = transcode(stock, data, raw, 'xwd', 1)
        candidate = transcode(vive, data, raw, 'xwd', 1)
        c_head,c_rows,c_pad = pixels_only(candidate)
        s_head,s_rows,_ = pixels_only(reference)
        assert (c_head,c_rows) == (s_head,s_rows), (fmt, 'active wire image')
        assert not any(c_pad), (fmt, 'padding')
        expected = transcode(stock, candidate, xwd(len(candidate)), 'rawvideo', 1)
        result = transcode(vive, candidate, xwd(len(candidate)), 'rawvideo', 1)
        assert result == expected, (fmt, 'public decode')
    return len(widths)


def bitmap(vive):
    raw = bytes((25,68,211,6,19,111,210,43))
    base = transcode(vive,raw,['-f','rawvideo','-pixel_format','monow','-video_size','32x2'],'xwd',1)
    start = header(base)[0]
    assert base[start:] == raw
    for unit in (8,16,32):
        for byte_order in (0,1):
            for bit_order in (0,1):
                data = bytearray(raw)
                if byte_order != bit_order:
                    bytewidth = unit // 8
                    for i in range(0,len(data),bytewidth): data[i:i+bytewidth] = data[i:i+bytewidth][::-1]
                if bit_order == 0:
                    data[:] = (int(f'{v:08b}'[::-1],2) for v in data)
                packet = fields(base[:start],order=byte_order,unit=unit,bitorder=bit_order,pad=32)+data
                assert transcode(vive,packet,xwd(len(packet)),'rawvideo',1) == raw, (unit,byte_order,bit_order)
    return 12


def check(stock, vive):
    count = 0
    with tarfile.open(STUDY / 'fixtures.tar.gz') as images:
        for member in images.getmembers():
            if not member.name.endswith('.xwd'):
                continue
            name = member.name.removesuffix('.xwd')
            match = re.fullmatch(r'xorg-(\d+)x(\d+)-(\d+)', name)
            w, h, depth = map(int, match.groups())
            fmt = {8:'pal8',15:'rgb555le',16:'rgb565le',24:'bgra'}[depth]
            pixels = images.extractfile(name+'.raw').read()
            packet = images.extractfile(name+'.xwd').read()
            raw = ['-f','rawvideo','-pixel_format',fmt,'-video_size',f'{w}x{h}']
            for exe in (stock, vive):
                result = transcode(exe, packet * 2, xwd(len(packet)), 'rawvideo', 2)
                assert result == pixels * 2, (exe, name, 'X.org pixels', len(result), len(pixels)*2)
            reference = transcode(stock, pixels, raw, 'xwd', 1)
            candidate = transcode(vive, pixels, raw, 'xwd', 1)
            assert candidate == reference, (name, 'encoded packet', len(candidate), len(reference))
            assert transcode(stock, candidate, xwd(len(candidate)), 'rawvideo', 1) == pixels, (name, 'round trip')
            count += 4
            if depth == 8:
                hsize, n = header(packet)[0], header(packet)[19]
                entries = [packet[hsize+i*12:hsize+(i+1)*12] for i in range(n)]
                reordered = packet[:hsize]+b''.join(reversed(entries))+packet[hsize+12*n:]
                assert transcode(vive,reordered,xwd(len(reordered)),'rawvideo',1) == pixels, (name, 'palette indices')
                count += 1
    for name, packet in [('truncated', packet[:37]),('version',fields(packet,version=6)),
                         ('layout',fields(packet,layout=4)),('unit',fields(packet,unit=5)),
                         ('colors',fields(packet,colors=257)),('pitch',fields(packet,pitch=0))]:
        for exe in (stock,vive):
            command = [exe,'-nostdin','-v','error','-xerror',*xwd(len(packet)),'-i','pipe:0',
                       '-c:v','rawvideo','-f','rawvideo','pipe:1']
            run = subprocess.run(command,input=packet,capture_output=True)
            assert run.returncode and not run.stdout, (name,exe,run.returncode)
        count += 1
    return count + formats(stock,vive) + bitmap(vive)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock-build',type=Path,required=True)
    p.add_argument('--vive-build',type=Path,required=True)
    a = p.parse_args()
    print(f'{check(a.stock_build.resolve() / "ffmpeg", a.vive_build.resolve() / "ffmpeg")} XWD image cases')
