"""Construct independent ALAC packets, including signed PCM, low bits and adaptive Rice zero runs."""
import json
from pathlib import Path
import struct
import subprocess

OFFSETS=((0,),(0,1),(2,0,1),(2,0,1,3),(2,0,1,3,4),(2,0,1,4,5,3),(2,0,1,4,5,6,3),(2,6,7,0,1,4,5,3))
ELEMENTS=((0,),(1,),(0,1),(0,1,0),(0,1,1),(0,1,1,0),(0,1,1,0,0),(0,1,1,1,0))

def bits(v,width):
    return format(v&((1<<width)-1),f"0{width}b") if width else ""
def packet(s):
    s+="0"*(-len(s)%8)
    return int(s,2).to_bytes(len(s)//8,"big") if s else b""
def signed(v,width):
    mask=(1<<width)-1;v&=mask;return v-(1<<width) if v>>(width-1) else v
def cookie(depth=16,ch=2,maximum=4096,initial=10,mult=40,rice=14,hz=44100):
    return struct.pack(">I4sII6BHIII",36,b"alac",0,maximum,0,depth,mult,initial,rice,ch,255,0,0,hz)
def prefix(tag,n,extra,raw,explicit=True):
    return bits(tag,3)+bits(0,16)+bits(explicit,1)+bits(extra//8,2)+bits(raw,1)+(bits(n,32) if explicit else "")
def pcm(planes,depth):
    words=bytearray()
    for row in zip(*planes):
        for v in row:
            if depth==16:words.extend(struct.pack("<H",v&65535))
            else:words.extend(struct.pack("<I",(v<<(32-depth))&0xffffffff))
    return bytes(words)
def raw(depth=16,ch=2,n=31,explicit=True,lfe=False):
    body=[];stage=0;planes=[[(i*57+c*911)%4095-2047 for i in range(n)] for c in range(ch)]
    for tag in ELEMENTS[ch-1]:
        width=2 if tag==1 else 1;offset=OFFSETS[ch-1][stage];stage+=width
        if lfe and tag==0:tag=3
        body.append(prefix(tag,n,8 if depth==32 and width==2 else 0,True,explicit))
        for i in range(n):
            body.extend(bits(planes[c][i],depth) for c in range(offset,offset+width))
    return packet("".join(body)+bits(7,3)),pcm(planes,depth)
def scalar(value,k,bps):
    divisor=(1<<k)-1;quot,rem=divmod(value,divisor)
    if quot>=9:return '1'*9+bits(value,bps)
    unary='1'*quot+'0'
    if k==1:return unary
    return unary+(bits(rem+1,k) if rem else '0'*(k-1))
def rice(values,bps,initial,maximum,mult):
    pieces=[];history=initial;sign=0;i=0
    while i<len(values):
        v=values[i];val=(v<<1) if v>=0 else (-v<<1)-1
        k=min(((history>>9)+3).bit_length()-1,maximum)
        assert val>=sign
        pieces.append(scalar(val-sign,k,bps));sign=0
        history=65535 if val>65535 else (history+val*mult-((history*mult&0xffffffff)>>9))&0xffffffff
        if history<128 and i+1<len(values):
            run=0
            while i+run+1<len(values) and values[i+run+1]==0:run+=1
            k=min(7-max(0,history.bit_length()-1)+((history+16)>>6),maximum)
            pieces.append(scalar(run,k,16));i+=run;history=0;sign=int(run<=65535)
        i+=1
    return ''.join(pieces)
def compressed(depth=24,ch=2,n=47,extra=8,order=0,pred=0,shift=2,weight=3,bug=0,zero=False,initial=10,mult=40):
    out=[None]*ch;body=[];stage=0
    for tag in ELEMENTS[ch-1]:
        channels=2 if tag==1 else 1;idx=OFFSETS[ch-1][stage];stage+=channels
        bps=depth-extra+channels-1;assert 1<=bps<=32 and order in (0,31)
        body.append(prefix(tag,n,extra,False)+bits(shift,8)+bits(weight,8))
        residual=[];low=[];values=[]
        for c in range(channels):
            body.append(bits(pred,4)+bits(6,4)+bits(4,3)+bits(order,5)+bits(0,16)*order)
            residual.append([0 if zero or i%13<5 else (i*7+c*3)%27-13 for i in range(n)])
            low.append([(i*11+c+1)&((1<<extra)-1) for i in range(n)])
        if extra:
            for i in range(n):body.extend(bits(low[c][i],extra) for c in range(channels))
        for c,row in enumerate(residual):
            body.append(rice(row,bps,initial,14,mult));v=row.copy()
            for _ in range(int(pred==15)+int(order==31)):
                for i in range(1,n):v[i]=signed(v[i-1]+v[i],bps)
            values.append(v)
        def restore():
            for c in range(channels):
                for i in range(n):values[c][i]=signed((values[c][i]<<extra)|low[c][i],32)
        if extra and channels==2 and bug:restore()
        if channels==2 and weight:
            for i in range(n):
                a,b=values[0][i],values[1][i];a=signed(a-(signed(b*weight,32)>>shift),32)
                values[0][i],values[1][i]=signed(b+a,32),a
        if extra and (channels==1 or not bug):restore()
        for c in range(channels):out[idx+c]=values[c]
    return packet(''.join(body)+bits(7,3)),pcm(out,depth)
def unhex(view):
    return bytes.fromhex(''.join(line[10:50].replace(' ','') for line in view.splitlines() if ':' in line))
def extract(ffprobe,path):
    j=subprocess.check_output([ffprobe,"-v","error","-select_streams","a:0","-show_entries","stream=extradata:packet=data",
        "-show_data","-show_streams","-show_packets","-of","json",path])
    data=json.loads(j);return unhex(data['streams'][0]['extradata']),[unhex(x['data']) for x in data['packets']]
