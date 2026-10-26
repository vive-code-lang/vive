"""A small Annex-B CAVLC stream with two PCM reference pictures and a bidirectional slice."""
import random
import struct

WIDTH, HEIGHT = 96, 64


class Bits:
    def __init__(self):
        self.data = bytearray()
        self.byte = self.used = 0

    def bits(self, value, width):
        for shift in range(width-1, -1, -1):
            self.byte = self.byte*2 + ((value >> shift) & 1)
            self.used += 1
            if self.used == 8:
                self.data.append(self.byte)
                self.byte = self.used = 0

    def ue(self, value):
        self.bits(value+1, (value+1).bit_length()*2-1)

    def se(self, value):
        self.ue(2*abs(value) - (value>0))

    def align(self):
        if self.used:
            self.bits(0, 8-self.used)

    def nal(self, header):
        self.bits(1,1)
        self.align()
        escaped = bytearray(b"\x00\x00\x00\x01"+bytes([header]))
        zeros = 0
        for byte in self.data:
            if zeros == 2 and byte <= 3:
                escaped.append(3)
                zeros = 0
            escaped.append(byte)
            zeros = zeros+1 if byte == 0 else 0
        return bytes(escaped)


def parameter_sets(depth, chroma, field=False):
    s=Bits()
    s.bits(244,8); s.bits(0,8); s.bits(31,8); s.ue(0)
    s.ue(chroma); s.ue(depth-8); s.ue(depth-8); s.bits(0,2)
    s.ue(0); s.ue(0); s.ue(2); s.ue(2); s.bits(0,1)
    s.ue(WIDTH//16-1); s.ue(HEIGHT//(32 if field else 16)-1); s.bits(not field,1)
    if field: s.bits(0,1)  # no MBAFF flag on a field picture
    s.bits(1,1); s.bits(0,2)
    p=Bits()
    p.ue(0); p.ue(0); p.bits(0,2); p.ue(0); p.ue(0); p.ue(0); p.bits(0,3)
    p.se(0); p.se(0); p.se(0); p.bits(1,1); p.bits(0,2)
    return s.nal(0x67)+p.nal(0x68)


def sample(x,y,plane,anchor,depth,group):
    # Different reference pictures and components with full-depth variation.
    mask=(1<<depth)-1
    return ((x*37 + y*59 + (x*y*13 ^ y*7) + plane*151 + anchor*331 + group*23)*17) & mask


def anchor_frame(depth,chroma,group,anchor,long_ref,field=False):
    b=Bits(); b.ue(0); b.ue(2); b.ue(0); b.bits(anchor,4)
    if field: b.bits(2,2)  # top field
    if not anchor: b.ue(group)
    b.bits(4*anchor,6)
    if not anchor:
        b.bits(0,1); b.bits(long_ref,1)
    else:
        b.bits(0,1)   # automatic reference-picture marking
    b.se(0); b.ue(1)  # disable in-loop filtering
    for my in range(HEIGHT//(32 if field else 16)):
        for mx in range(WIDTH//16):
            b.ue(25); b.align()  # I_PCM
            for comp in range(3):
                w=8 if comp else 16
                h=8 if comp and chroma==1 else 16
                for y in range(my*h,(my+1)*h):
                    for x in range(mx*w,(mx+1)*w):
                        b.bits(sample(x,y,comp,anchor,depth,group),depth)
    return b.nal(0x65 if not anchor else 0x41)


def expected_anchor(depth,chroma,group,anchor):
    raw=bytearray()
    for comp in range(3):
        w=WIDTH//2 if comp else WIDTH
        h=HEIGHT//2 if comp and chroma==1 else HEIGHT
        for y in range(h):
            for x in range(w):
                value=sample(x,y,comp,anchor,depth,group)
                raw.extend(bytes([value]) if depth==8 else struct.pack("<H",value))
    return raw


def phase(group, macroblock, ref_list):
    return (group*8 + macroblock//3 + ref_list*23) % 64


def bidirectional(group,long_ref,macroblock):
    # One macroblock per slice makes the top-left motion predictor zero.
    # Eight groups cycle that first partition through all 64 fractional phases.
    b=Bits()
    b.ue(macroblock); b.ue(1); b.ue(0); b.bits(2,4); b.bits(2,6)
    b.bits(1,1); b.bits(0,1)  # direct spatial, one active reference per list
    b.bits(long_ref,1)
    if long_ref:
        b.ue(2); b.ue(0); b.ue(3)  # select long-term anchor 0 on list 0
    b.bits(long_ref,1)
    if long_ref:
        b.ue(0); b.ue(0); b.ue(3)  # short picture 1 (current frame_num is 2) on list 1
    b.se(0); b.ue(1)
    shape=macroblock%3
    b.ue(0)  # no skipped macroblocks
    b.ue(3 if shape==0 else 22)  # B_Bi_16x16 or B_8x8
    if shape:
        for _ in range(4):
            b.ue(3 if shape==1 else 12)  # Bi_8x8 or Bi_4x4
    rng=random.Random(264*group+macroblock)
    for ref_list in range(2):
        ph=phase(group,macroblock,ref_list)
        b.se(ph&7); b.se(ph>>3)
        for _ in range(1,(1,4,16)[shape]):
            b.se(rng.randrange(-12,13)); b.se(rng.randrange(-12,13))
    b.ue(0)  # no residual coefficients
    return b.nal(0x01)


def stream(depth=8, chroma=1, groups=1):
    data=bytearray()
    for g in range(groups):
        long_ref=g%2
        data.extend(parameter_sets(depth,chroma))
        data.extend(anchor_frame(depth,chroma,g,0,long_ref))
        data.extend(anchor_frame(depth,chroma,g,1,long_ref))
        for mb in range((WIDTH//16)*(HEIGHT//16)):
            data.extend(bidirectional(g,long_ref,mb))
    return data

def check_original_pixels(decoded,depth,chroma,groups):
    unit=1+(depth>8)
    cw,ch=WIDTH//2,HEIGHT//(2 if chroma==1 else 1)
    size=(WIDTH*HEIGHT+2*cw*ch)*unit
    assert len(decoded)==3*groups*size
    tested=0
    for g in range(groups):
        base=3*g*size
        for offset,anchor in ((0,0),(2,1)):
            assert decoded[base+offset*size:base+(offset+1)*size] == expected_anchor(depth,chroma,g,anchor)
        # Verify the first bi-predicted partition of every independently coded
        # macroblock using only its source pictures and the requested motion.
        for mb in range((WIDTH//16)*(HEIGHT//16)):
            w=(8,4,2)[mb%3]; h=w*(2 if chroma==2 else 1)
            ox=(mb%(WIDTH//16))*8; oy=(mb//(WIDTH//16))*(16 if chroma==2 else 8)
            for comp in (1,2):
                for yy in range(h):
                    for xx in range(w):
                        preds=[]
                        for ref_list in (0,1):
                            ph=phase(g,mb,ref_list); dx,dy=ph&7,ph>>3
                            dy*=2 if chroma==2 else 1
                            x=ox+xx; y=oy+yy+dy//8; dy%=8
                            total=0
                            for v,vy in ((0,8-dy),(1,dy)):
                                for u,ux in ((0,8-dx),(1,dx)):
                                    atx=min(x+u,cw-1); aty=min(y+v,ch-1)
                                    total+=sample(atx,aty,comp,ref_list,depth,g)*ux*vy
                            preds.append((total+32)//64)
                        expected=(preds[0]+preds[1]+1)//2
                        at=base+size+(WIDTH*HEIGHT+(comp-1)*cw*ch+(oy+yy)*cw+ox+xx)*unit
                        got=int.from_bytes(decoded[at:at+unit],"little")
                        assert got==expected,(depth,chroma,g,mb,xx,yy,expected,got)
                        tested+=1
    return tested

def field_stream(depth=8,chroma=1):
    # Complementary field pair: the bottom P field references the top field
    # of the same picture allocation. Every macroblock is 16x16 with MV zero.
    data=bytearray(parameter_sets(depth,chroma,field=True))
    data.extend(anchor_frame(depth,chroma,0,0,False,field=True))
    b=Bits(); b.ue(0); b.ue(0); b.ue(0); b.bits(0,4); b.bits(3,2); b.bits(1,6)
    b.bits(0,1); b.bits(0,1); b.bits(0,1); b.se(0); b.ue(1)
    for _ in range((WIDTH//16)*(HEIGHT//32)):
        b.ue(0); b.ue(0); b.se(0); b.se(0); b.ue(0)
    data.extend(b.nal(0x41))
    return data


def check_field_pixels(raw,depth,chroma):
    pixels=bytearray()
    for c in range(3):
        w=WIDTH if not c else WIDTH//2
        h=HEIGHT if not c or chroma==2 else HEIGHT//2
        for y in range(h):
            for x in range(w):
                value=sample(x,y//2,c,0,depth,0)
                if c and chroma==1 and y%2:
                    below=sample(x,min(y//2+1,h//2-1),c,0,depth,0)
                    value=(6*value+2*below+4)//8
                pixels.extend(bytes([value]) if depth==8 else struct.pack("<H",value))
    assert raw==pixels
    return len(pixels)//(1+(depth>8))
