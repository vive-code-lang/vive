"""Replay HEVC SDP, RTP packets and whole coded streams through the registered payload handler."""
import argparse
import base64
from dataclasses import dataclass
from pathlib import Path
import re
import struct
import subprocess

HERE = Path(__file__).resolve().parent
RESET, SDP, PAYLOAD, RTP, DRAIN = range(5)
START = b"\0\0\0\1"


@dataclass
class Request:
    op: int
    data: bytes = b""
    flags: int = 0
    seq: int = 0
    clock: int = 0

    def wire(self):
        return struct.pack(">IBBHI",len(self.data),self.op,self.flags,self.seq,self.clock) + self.data


def sdp(line, flags=0, fail_at=0):
    return Request(SDP, line.encode(), flags, fail_at)


def packet(kind, data, layer=0, tid=1, f=0):
    return bytes([(f << 7) | (kind << 1) | (layer >> 5), ((layer & 31) << 3) | tid]) + data


def headers(data):
    marks = list(re.finditer(rb"\x00\x00(?:\x00)?\x01", data))
    return [data[m.end():marks[i+1].start() if i+1 < len(marks) else len(data)] for i,m in enumerate(marks)]


def aggregate(units, don=False):
    fields = []
    for i, unit in enumerate(units):
        if i and don:
            fields.append(bytes([i & 255]))
        fields.append(struct.pack(">H",len(unit)) + unit)
    return packet(48, (b"\x10\x00" if don else b"") + b"".join(fields))


def fragments(unit, mtu, don=False):
    prefix = bytes([(unit[0] & 0x81) | 98, unit[1]])
    n = len(unit)-2
    for offset in range(0, n, mtu):
        typ = (unit[0] >> 1) & 63
        flags = (128 if offset == 0 else 0) | (64 if offset + mtu >= n else 0)
        yield prefix + bytes([typ | flags]) + (b"\x10\x01" if don else b"") + unit[2+offset:2+offset+mtu]


def transport(payload,seq,stamp,marker=False):
    return struct.pack(">BBHII",128,96 | (128 if marker else 0),seq & 65535,stamp & 0xffffffff,0x123a456b) + payload


def controls():
    yield Request(RESET)
    for text in ("", "fmtp", "FMTp:96 profile-id=99", "framesize:96 128-72", "fmtp:96 profile-id=-32x",
                 "fmtp:96 profile-id=+42;sprop-pps=QgE=;sprop-no=xxx;sprop-vps=QAE=;sprop-sps=QgA=;sprop-sei=TwE=",
                 "fmtp:96 sprop-vps=!,Iw=,QAE=,;sprop-vps=AA==;sprop-sei=%%%;sprop-max-don-diff=-3",
                 "fmtp:96 profile-id=92233720368547758079", "fmtp:96 sprop-depack-buf-nalus=4294967295",
                 "fmtp:96 profile-id-shadow=71;sprop-depack-buf-nalus=not-a-number"):
        yield sdp(text)
    yield sdp("framesize:96 640-480",1)
    for threshold in (1,36,69,72,75,78,82,95,256):
        yield sdp("fmtp:96 sprop-vps=AAE=;sprop-sps=BBM=;sprop-pps=CCQ=",128,threshold)
    unit = packet(19,b'\x80test')
    for don in (False,True):
        yield Request(RESET)
        if don:
            yield sdp("fmtp:96 sprop-max-don-diff=2;sprop-max-don-diff=0;sprop-depack-buf-nalus=-1")
        for kind in range(64):
            for lid,tid in ((0,1),(0,7),(0,0),(1,1),(32,2)):
                yield Request(PAYLOAD,packet(kind,b'\x01\x02\x03\x04',lid,tid,kind & 1),seq=kind,clock=0xfffffff0)
        for payload in (b'', b'a', b'ab', aggregate([unit,unit],don), aggregate([b'',unit,b''],don),
                        aggregate([],don), packet(48,b'\x00'), packet(48,b'\xff\xfa\x00')):
            yield Request(PAYLOAD,payload)
        for fu in (0,0x40,0x80,0xc0):
            for n in range(8):
                yield Request(PAYLOAD,packet(49,bytes([fu | 17]) + bytes(n)),2)
        fragment = list(fragments(unit,2,don))[0]
        for src in (unit,fragment,aggregate([unit],don)):
            yield Request(PAYLOAD,src,128,1)
    yield Request(RESET,flags=4)
    # Wrap sequence numbers and media timestamps and release out-of-order packets.
    for n in (65532,65533,65535,65534,65536,65537,65541,65538,65539,65540):
        stamp = (0xffffff00 + (n-65532)*3600) & 0xffffffff
        yield Request(RTP,transport(unit,n,stamp,n & 1))
    yield Request(DRAIN)
    yield Request(RTP,b'\x10\x01bad')
    yield Request(DRAIN)


def events(binary, count):
    out=[]
    at=0
    for _ in range(count):
        fields=struct.unpack_from(">iiiIqqiiii",binary,at)
        x,y=fields[-2:]
        at+=48
        out.append((fields,binary[at:at+x],binary[at+x:at+x+y]))
        at+=x+y
    if at!=len(binary):
        raise ValueError(f'{len(binary)-at} unconsumed output bytes')
    return out


def run(build,requests):
    proc=subprocess.run([build/'rtp-hevc-client'],input=b''.join(r.wire() for r in requests),capture_output=True,check=True)
    logs=re.sub(rb' @ 0x[\da-fA-F]+',b'',proc.stderr).splitlines()
    return events(proc.stdout,len(requests)),logs


def decode(build,data,codec="hevc"):
    r=subprocess.run([build/'ffmpeg','-nostdin','-hide_banner','-v','error','-threads','1','-f',codec,'-i','pipe:0',
                      '-map','0:v:0','-f','framemd5','pipe:1'],input=data,capture_output=True,check=True)
    return r.stdout


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock',type=Path)
    p.add_argument('candidate',type=Path)
    p.add_argument('clips',type=Path,nargs='+')
    a=p.parse_args()
    builds=[a.stock.resolve(),a.candidate.resolve()]
    for b in builds:
        subprocess.run(['make','-f','Makefile','-f',HERE/'client.mk','rtp-hevc-client'],cwd=b,check=True)
    ops=list(controls())
    streams=[]
    for clip in a.clips:
        units=[u for u in headers(clip.read_bytes()) if len(u)>=2]
        expected=b''.join(START+u for u in units)
        for don in (False,True):
            sets=[u for u in units if 32 <= u[0] >> 1 <= 34]
            ops.append(Request(RESET))
            attrs=['sprop-'+name+'='+base64.b64encode(next(u for u in sets if u[0]>>1==kind)).decode()
                   for name,kind in (('vps',32),('sps',33),('pps',34))]
            attrs.append('sprop-max-don-diff='+str(int(don)))
            ops.append(sdp('fmtp:96 '+';'.join(attrs)))
            begin=len(ops)
            i=0
            while i<len(units):
                u=units[i]
                if i+1<len(units) and len(u)+len(units[i+1])<1000:
                    payloads=[aggregate(units[i:i+2],don)]
                    i+=1
                elif len(u)>500:
                    payloads=list(fragments(u,350,don))
                else:
                    payloads=[u]
                for j, x in enumerate(payloads):
                    seq = len(ops) - begin + 1
                    ops.append(Request(RTP, transport(x, seq, i * 3600, j + 1 == len(payloads))))
                i+=1
            streams.append((clip.name,don,begin,len(ops),expected))
    left,ll=run(builds[0],ops)
    right,rl=run(builds[1],ops)
    for i,(a,b) in enumerate(zip(left,right)):
        if a!=b:
            raise ValueError(f'case {i} op {ops[i].op}, {ops[i].data[:50]!r}: {a[0]} != {b[0]}')
    if ll!=rl:
        diff=next(((i,a,b) for i,(a,b) in enumerate(zip(ll,rl)) if a!=b),(None,len(ll),len(rl)))
        raise ValueError(f'diagnostic differs: {diff}')
    frames=0
    for name,don,begin,end,expected in streams:
        data=b''.join(row[2] for row in right[begin:end])
        if data!=expected:
            raise ValueError(f'{name} DONL={don}: Annex B reassembly differs')
        planes=decode(builds[1],data)
        if planes!=decode(builds[0],expected):
            raise ValueError(f'{name} DONL={don}: decoded frames differ')
        frames+=sum(bool(re.match(rb'\s*\d+,',x)) for x in planes.splitlines())
    print(f'{len(ops)} SDP/RTP events, {len(ll)} diagnostics, {len(streams)} reassembled streams, {frames} decoded frames matched')


if __name__=='__main__':
    main()
