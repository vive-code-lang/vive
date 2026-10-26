"""Encode and decode single-stream gray8 FFV1 v0 AVI using checked Vive frames."""
import argparse
import ctypes as C
from fractions import Fraction
from pathlib import Path
import struct
import sys

U=C.c_uint64
ABI=[C.c_void_p,C.c_size_t]*7+[U]*3+[C.POINTER(U)]
HERE=Path(__file__).resolve().parent


class GrayCodec:
    def __init__(self,library,w,h):
        if not (1<=w<=32767 and 1<=h<=32767):raise ValueError("invalid AVI gray dimensions")
        self.w,self.h=w,h
        self.lib=C.CDLL(str(library.resolve()))
        self.work=[C.create_string_buffer(n) for n in ((w+2)*2,(w+2)*2,w*2,2560,5328)]
        self.previous=False

    def frame(self,source,encode,key=0):
        method=self.lib.vive_ffv1_gray_encode if encode else self.lib.vive_ffv1_gray_decode
        method.argtypes=ABI;method.restype=C.c_bool
        size=self.w*self.h
        output=C.create_string_buffer(size*4+64 if encode else size)
        fields=[]
        for area in (source,output,*self.work):fields.extend([area,len(area)])
        result=U()
        if not method(*fields,self.w,self.h,key if encode else int(self.previous),C.byref(result)):
            raise ValueError("FFV1 gray profile refused the frame")
        self.previous=True
        return bytes(output)[:result.value] if encode else bytes(output)


def chunk(tag,data):
    return tag+struct.pack("<I",len(data))+data+bytes(len(data)&1)


def listing(tag,chunks):
    return chunk(b"LIST",tag+b"".join(chunks))


def avi(w,h,rate,packets):
    maximum=max(map(len,packets))
    avih=struct.pack("<14I",round(1_000_000/rate),0,0,0x10,len(packets),0,1,maximum,w,h,0,0,0,0)
    strh=struct.pack("<4s4sIHH8I4h",b"vids",b"FFV1",0,0,0,0,rate.denominator,rate.numerator,0,
                     len(packets),maximum,0xffffffff,0,0,0,w,h)
    strf=struct.pack("<IiiHH4sIiiII",40,w,h,1,8,b"FFV1",w*h,0,0,0,0)
    header=listing(b"hdrl",[chunk(b"avih",avih),listing(b"strl",[chunk(b"strh",strh),chunk(b"strf",strf)])])
    body=[];index=[];offset=4
    for packet in packets:
        framed=chunk(b"00dc",packet)
        index.append(struct.pack("<4sIII",b"00dc",0x10 if packet[0] else 0,offset,len(packet)))
        body.append(framed);offset+=len(framed)
    return chunk(b"RIFF",b"AVI "+header+listing(b"movi",body)+chunk(b"idx1",b"".join(index)))


def chunks(data):
    pos=0
    while pos<len(data):
        if pos+8>len(data):raise ValueError("short RIFF chunk header")
        tag=data[pos:pos+4];n=struct.unpack_from("<I",data,pos+4)[0]
        stop=pos+8+n
        if stop+(n&1)>len(data):raise ValueError("short RIFF chunk body")
        yield tag,data[pos+8:stop]
        pos=stop+(n&1)


def parse_avi(data):
    top=list(chunks(data))
    if len(top)!=1 or top[0][0]!=b"RIFF" or top[0][1][:4]!=b"AVI ":raise ValueError("expected plain RIFF AVI")
    lists={v[:4]:v[4:] for k,v in chunks(top[0][1][4:]) if k==b"LIST"}
    streams=[v[4:] for k,v in chunks(lists[b"hdrl"]) if k==b"LIST" and v[:4]==b"strl"]
    if len(streams)!=1:raise ValueError("expected one FFV1 video stream")
    head=dict(chunks(streams[0]))
    if head[b"strh"][:8]!=b"vidsFFV1" or head[b"strf"][16:20]!=b"FFV1":raise ValueError("expected FFV1")
    w,h=struct.unpack_from("<ii",head[b"strf"],4)
    packets=[v for k,v in chunks(lists[b"movi"]) if k in (b"00dc",b"00db")]
    if not packets:raise ValueError("no video packets")
    return w,h,packets


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library",type=Path,required=True)
    modes=parser.add_subparsers(dest="op",required=True)
    enc=modes.add_parser("encode");enc.add_argument("--width",required=True,type=int);enc.add_argument("--height",required=True,type=int)
    enc.add_argument("--rate",type=Fraction,default=Fraction(25));enc.add_argument("--gop",type=int,default=12)
    modes.add_parser("decode");args=parser.parse_args()
    try:
        data=sys.stdin.buffer.read()
        if args.op=="encode":
            codec=GrayCodec(args.library,args.width,args.height);size=args.width*args.height
            if args.gop<1 or args.rate<=0 or not data or len(data)%size:raise ValueError("invalid gray frames, rate or GOP")
            packets=[codec.frame(data[off:off+size],True,int((off//size)%args.gop==0)) for off in range(0,len(data),size)]
            sys.stdout.buffer.write(avi(args.width,args.height,args.rate,packets))
        else:
            w,h,packets=parse_avi(data);codec=GrayCodec(args.library,w,h)
            for packet in packets:sys.stdout.buffer.write(codec.frame(packet,False))
    except (ValueError,KeyError,struct.error) as err:
        parser.exit(1,str(err)+"\n")


if __name__=="__main__":main()
