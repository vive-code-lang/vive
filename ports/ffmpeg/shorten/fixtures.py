"""Construct small independent Shorten files from explicit PCM, including the verbatim container header."""
import struct

def ur(value,width):
    return "0"*(value>>width)+"1"+(format(value&((1<<width)-1),f"0{width}b") if width else "")
def uint(value,width,version):
    if not version:return ur(value,width)
    k=value.bit_length();return ur(k,2)+ur(value,k)
def sr(value,width):
    folded=(value<<1) if value>=0 else (-value<<1)-1
    return ur(folded,width+1)
def packed(bits):
    bits+="0"*(-len(bits)%8)
    return int(bits,2).to_bytes(len(bits)//8,"big") if bits else b""

def audio_header(ch,bits,rate,samples,form):
    align=ch*(bits//8)
    if form=="wave":
        return struct.pack("<4sI4s4sIHHIIHH4sI",b"RIFF",36+samples*align,b"WAVE",b"fmt ",16,1,ch,rate,rate*align,align,bits,b"data",samples*align)
    exponent=rate.bit_length()-1
    rate80=struct.pack(">HQ",16383+exponent,rate<<(63-exponent))
    comm=struct.pack(">hIh",ch,samples,bits)+rate80
    return b"FORM"+struct.pack(">I",46+samples*align)+form.upper().encode()+b"COMM"+struct.pack(">I",18)+comm+b"SSND"+struct.pack(">III",8+samples*align,0,0)

def prefix(version,typ,ch,block,mean,order,embedded,skip=b""):
    bits=uint(typ,4,version)+uint(ch,0,version)
    if version:
        bits+=uint(block,8,version)+uint(order,2,version)+uint(mean,0,version)+uint(len(skip),1,version)
        bits+="".join(f"{x:08b}" for x in skip)
    if embedded:bits+=ur(9,2)+ur(len(embedded),5)+"".join(ur(x,8) for x in embedded)
    return bits

def basic(version=2,typ=5,ch=2,rate=44100,block=64,blocks=4,form="wave",embedded=True):
    if version==0:block=256
    width=8 if typ==2 else 16;ns=block*blocks
    hdr=audio_header(ch,width,rate,ns,form) if embedded else None
    whole=prefix(version,typ,ch,block,0,3,hdr,b"\x19\x25" if version else b"")
    pcm=bytearray()
    for n in range(blocks):
        planes=[]
        for c in range(ch):
            vals=[((27*i+13*n+11*c)%63)-31+(128 if typ==2 else 0) for i in range(block)]
            planes.append(vals)
            bias=128 if typ==2 and version else 0
            whole+=ur(0,2)+ur(4+(version==0),3)+"".join(sr(x-bias,4) for x in vals)
        for sample in zip(*planes):
            for val in sample:
                if typ==2:pcm.append(val)
                else:pcm.extend(struct.pack(">h" if form=="aifc" else "<h",val))
    whole+=ur(4,2)
    return b"ajkg"+bytes([version])+packed(whole),bytes(pcm)
