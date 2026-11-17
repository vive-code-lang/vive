"""Encode known samples through the Shorten fixed and quantized predictors and command stream."""
import struct
from shorten.fixtures import audio_header,prefix,ur,sr,uint,packed

def s32(value):
    return (value+0x80000000)%0x100000000-0x80000000

def toward_zero(value,denominator):
    return abs(value)//denominator*(-1 if value<0 else 1)

def predictive(version=2,ch=2,typ=5,mean=4,form="wave",stages=None):
    block=256 if version==0 else 64
    mean_slots=-1 if version==0 else mean
    wrap=3 if version==0 else 6;depth=8 if typ==2 else 16
    if stages is None:stages=[(0,0),(1,0),(2,1),(3,2),(7,0),(8,2),(7,31),(1,32),(0,0)]
    sizes=[block if version==0 or i<5 else block//2 for i in range(len(stages))]
    header=audio_header(ch,depth,44100,sum(sizes),form)
    parts=[prefix(version,typ,ch,block,max(mean_slots,0),wrap,header)]
    means=[[128 if typ==2 else 0]*max(1,mean_slots) for _ in range(ch)]
    history=[[0]*wrap for _ in range(ch)];out=bytearray();oldshift=0
    for frame,((cmd,shift),count) in enumerate(zip(stages,sizes)):
        if count!=block:parts.extend((ur(5,2),uint(count,block.bit_length()-1,version)));block=count
        if shift!=oldshift:parts.extend((ur(6,2),ur(shift,2)));oldshift=shift
        if frame==2:parts.extend((ur(9,2),ur(3,5),*(ur(x,8) for x in b"shn")))
        planes=[]
        for channel in range(ch):
            parts.append(ur(cmd,2))
            offsets=means[channel]
            if mean_slots==0:bias=offsets[0]
            elif mean_slots<0:bias=0
            else:
                bias=toward_zero(s32(sum(offsets)+(mean_slots//2 if version>=2 else 0)),mean_slots)
                if version>=2:bias>>=shift
            samples=[((i*7+frame*3+channel*5)%31)-15+(128 if typ==2 else 0) for i in range(block)] if cmd!=8 else [0]*block
            if frame in (6,7):samples=[(1 if (i+channel)%2 else -1) for i in range(block)]
            h=history[channel][:]
            if cmd!=8:
                width=5;parts.append(ur(width+(version==0),3))
                if cmd==7:
                    coeff=[8,-4,2] if version==0 else [8,-4,2,3,-1,1]
                    parts.extend((ur(len(coeff),2),*(sr(x,5) for x in coeff)))
                    for i in range(-len(coeff),0):h[i]=s32(h[i]-bias)
                else:coeff=[[],[1],[2,-1],[3,-3,1]][cmd]
                for x in samples:
                    initial=(32 if cmd==7 and version>1 else 0) if coeff else bias
                    predicted=s32(initial+sum(k*h[-1-j] for j,k in enumerate(coeff)))>>(5 if cmd==7 else 0)
                    y=s32(x-bias) if cmd==7 else x
                    parts.append(sr(s32(y-predicted),width))
                    h.append(y)
            if mean_slots>0:
                avg=toward_zero(sum(samples)+(block//2 if version>=2 else 0),block)
                offsets.pop(0);offsets.append(s32(avg<<shift) if version>=2 and shift<32 else 0 if version>=2 else avg)
            history[channel]=(history[channel]+samples)[-wrap:]
            plane=[s32(x<<shift) for x in samples]
            planes.append([max(0,min(255,x)) for x in plane] if typ==2 else [max(-32768,min(32767,x)) for x in plane])
        for row in zip(*planes):
            if typ==2:out.extend(row)
            else:out.extend(struct.pack((">" if form=="aifc" else "<")+str(ch)+"h",*row))
    parts.append(ur(4,2))
    return b"ajkg"+bytes([version])+packed("".join(parts)),bytes(out)


def malformed():
    v=2;header=audio_header(2,16,44100,128,"wave");aiff=audio_header(2,16,44100,128,"aiff")
    fields=lambda typ=5,ch=2,block=64,mean=0,lpc=3,skip=0:(
        uint(typ,4,v)+uint(ch,0,v)+uint(block,8,v)+uint(lpc,2,v)+uint(mean,0,v)+uint(skip,1,v))
    verb=lambda h:ur(9,2)+ur(len(h),5)+"".join(ur(x,8) for x in h)
    wire=lambda b:b"ajkg\x02"+packed(b)
    def changed(h,at,x):return h[:at]+x+h[at+len(x):]
    rows={"missing_magic":(b"ajkH\x02"+bytes(50),"missing shorten magic"),
          "zero_channels":(wire(fields(ch=0)),"No channels reported"),
          "nine_channels":(wire(fields(ch=9)),"too many channels"),
          "zero_block":(wire(fields(block=0)),"invalid or unsupported block size"),
          "large_block":(wire(fields(block=65536)),"invalid or unsupported block size"),
          "large_lpc":(wire(fields(lpc=1025)),"maxnlpc is"),
          "large_mean":(wire(fields(mean=32769)),"nmean is"),
          "large_skip":(wire(fields(skip=999)),"invalid skip_bytes"),
          "not_verbatim":(wire(fields()+ur(0,2)),"missing verbatim section"),
          "small_header":(wire(fields()+ur(9,2)+ur(43,5)),"header is wrong size"),
          "large_header":(wire(fields()+ur(9,2)+ur(16384,5)),"header is wrong size")}
    for name,h,msg in (
        ("magic_header",b"TTA1"+header[4:],"unsupported bit packing"),
        ("wave_tag",changed(header,8,b"WAV?"),"missing WAVE tag"),
        ("wave_fmt",changed(header,12,b"JUNK"),"no fmt chunk"),
        ("wave_fmt_small",changed(header,16,(15).to_bytes(4,"little")),"fmt chunk was too short"),
        ("wave_codec",changed(header,20,b"\x06\0"),"unsupported wave format"),
        ("wave_bits",changed(header,34,b"\x18\0"),"unsupported number of bits"),
        ("aiff_tag",changed(aiff,8,b"AIF?"),"missing AIFF tag"),
        ("aiff_comm",changed(aiff,12,b"JUNK"),"no COMM chunk"),
        ("aiff_comm_small",changed(aiff,16,(17).to_bytes(4,"big")),"COMM chunk was too short"),
        ("aiff_depth",changed(aiff,26,b"\0\x18"),"unsupported number of bits"),
        ("aiff_exp",changed(aiff,28,b"\0\1"),"exp -16445"),
        ("aiff_unknown",aiff[:12]+b"JUNK\0\0\0\x03abc\x00"+aiff[12:],None),
        ("wave_unknown",header[:12]+b"JUNK\x03\0\0\0abc"+header[12:],None)):
        rows[name]=wire(fields()+verb(h)+ur(8,2)*2+ur(4,2)),msg
    for name,cmd,msg in (
        ("unknown",ur(11,2),"unknown shorten function 11"),
        ("shift",ur(6,2)+ur(33,2),"bitshift 33 is invalid"),
        ("grow",ur(5,2)+uint(65,6,v),"Increasing block size"),
        ("zero",ur(5,2)+uint(0,6,v),"invalid or unsupported block size"),
        ("verbatim_length",ur(9,2)+ur(99,5),"verbatim length 99 invalid"),
        ("residual",ur(2,2)+ur(31,3),"residual size unsupportd: 31"),
        ("predictor",ur(7,2)+ur(0,3)+ur(4,2),"invalid pred_order 4")):
        rows["command_"+name]=wire(fields()+verb(header)+cmd+ur(4,2)),msg
    rows["legacy_zero_residual"]=(b"ajkg\0"+packed(prefix(0,5,2,256,0,3,header)+ur(0,2)+ur(0,3)+ur(4,2)),"residual size unsupportd: -1")
    rows["unknown_type"]=(wire(fields(typ=8)+verb(header)+ur(4,2)),"unknown audio type")
    mono=prefix(2,5,1,64,0,3,audio_header(1,16,44100,64,"wave"))
    rows["trailing_zero_length"]=(wire(mono+ur(9,2)+"1"),"verbatim length 0 invalid")
    tail=fields()[len(uint(5,4,v)+uint(2,0,v)):]+verb(header)+ur(4,2)
    rows["channel_width"]=(wire(uint(5,4,v)+ur(32,2)+tail),"too many channels: -1094995529")
    rows["channel_sign"]=(wire(uint(5,4,v)+ur(31,2)+ur(0x80000000,31)+tail),"too many channels: -2147483648")
    rows["type_width"]=(wire(ur(32,2)+uint(2,0,v)+tail),"unknown audio type")
    return rows

