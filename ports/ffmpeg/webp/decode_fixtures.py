"""Construct small VP8L streams that select specific entropy and transform branches."""
from collections import Counter
import struct

ORDER = (17,18,0,1,2,3,4,5,16,6,7,8,9,10,11,12,13,14,15)


def riff_chunk(kind, body, pad=0):
    padding = bytes([pad]) if len(body) & 1 else b''
    return kind + struct.pack('<I', len(body)) + body + padding


def riff(chunks):
    body = b'WEBP' + b''.join(chunks)
    return b'RIFF' + struct.pack('<I', len(body)) + body


class Bits:
    def __init__(self):
        self.data=bytearray();self.pos=0

    def put(self,value,width):
        for i in range(width):
            if self.pos%8==0: self.data.append(0)
            self.data[-1]|=((value>>i)&1)<<(self.pos%8)
            self.pos+=1

    def prefix(self,value,width):
        for i in reversed(range(width)): self.put(value>>i,1)


def packet(bits,w,h):
    header=struct.pack('<BI',0x2f,(w-1)|((h-1)<<14)|(1<<28))
    return riff([riff_chunk(b'VP8L',header+bits.data)])


def canonical(lengths):
    counts=Counter(lengths.values())
    starts={};value=0
    for width in range(1,max(counts)+1):
        value=(value+counts[width-1])<<1
        starts[width]=value
    codes={}
    for s,width in sorted(lengths.items()):
        codes[s]=(starts[width],width);starts[width]+=1
    return codes


def simple(b,symbols):
    b.put(1,1);b.put(len(symbols)-1,1)
    b.put(symbols[0]>1,1);b.put(symbols[0],8 if symbols[0]>1 else 1)
    if len(symbols)==2: b.put(symbols[1],8)


def normal(b,lengths):
    # A four-bit canonical code-length tree for literal lengths 0 through 15.
    b.put(0,1);b.put(15,4)
    for s in ORDER: b.put(4 if s<16 else 0,3)
    n=max(2,max(lengths)+1)
    width=max(2,((n-2).bit_length()+1)//2*2)
    b.put(1,1);b.put((width-2)//2,3);b.put(n-2,width)
    for s in range(n): b.prefix(lengths.get(s,0),4)


def tree(b,symbols):
    symbols=sorted(set(symbols)) or [0]
    if len(symbols)<=2 and max(symbols)<256:
        simple(b,symbols)
    else:
        depth=(len(symbols)-1).bit_length()
        short=(1<<depth)-len(symbols)
        lengths={s:(max(1,depth-1) if i<short else max(1,depth)) for i,s in enumerate(symbols)}
        normal(b,lengths)
        if len(symbols)>1: return canonical(lengths)
    if len(symbols)==1: return {symbols[0]:(0,0)}
    return {s:(i,1) for i,s in enumerate(symbols)}


def length_code(n):
    for code in range(40):
        if code<4:
            if n==code+1: return code,0,0
        else:
            width=(code-2)//2
            base=((2+(code&1))<<width)+1
            if base<=n<base+(1<<width): return code,n-base,width
    raise ValueError(n)


def literal(r,g,b,a=255):
    return ('literal',(r,g,b,a))


def group(b,tokens):
    channels=[[] for _ in range(5)]
    for tag,value in tokens:
        if tag=='literal':
            r,g,blue,a=value
            for i,s in enumerate((g,r,blue,a)): channels[i].append(s)
        elif tag=='copy':
            length,distance=value
            channels[0].append(256+length_code(length)[0]);channels[4].append(length_code(distance)[0])
        else: channels[0].append(280+value)
    return [tree(b,ch) for ch in channels]


def write_tokens(b,tokens,codes):
    def symbol(channel,s): b.prefix(*codes[channel][s])
    for tag,value in tokens:
        if tag=='literal':
            r,g,blue,a=value
            for i,s in enumerate((g,r,blue,a)): symbol(i,s)
        elif tag=='copy':
            for i,n in zip((0,4),value):
                c,extra,width=length_code(n)
                symbol(i,c+256 if i==0 else c);b.put(extra,width)
        else: symbol(0,280+value)


def entropy(b,tokens,main=False,cache=0):
    b.put(bool(cache),1)
    if cache: b.put(cache,4)
    if main: b.put(0,1)
    write_tokens(b,tokens,group(b,tokens))


def direct(tokens,w,h,cache=0):
    b=Bits();b.put(0,1);entropy(b,tokens,True,cache)
    return packet(b,w,h)


def transform(b,kind,tile,aux):
    b.put(1,1);b.put(kind,2)
    if kind in (0,1): b.put(tile-2,3)
    if kind==3: b.put(len(aux)-1,8)
    if kind!=2: entropy(b,aux)


def with_transforms(w,h,transforms,residuals):
    b=Bits()
    for kind,tile,aux in transforms: transform(b,kind,tile,aux)
    b.put(0,1);entropy(b,residuals,True)
    return packet(b,w,h)


def literal_grid(w,h):
    return [literal((77*x+122*y)%256,(149*x+51*y)%256,(211*x-19*y)%256,(3*x-11*y)%256)
            for y in range(h) for x in range(w)]


def valid():
    w,h=9,7
    for mode in range(14):
        yield f'predict-{mode}',with_transforms(w,h,[(0,2,[literal(0,mode,0)]*6)],literal_grid(w,h))
    cols=[literal(129,63,245),literal(2,128,71),literal(71,231,145)]*2
    for order in ((1,),(2,),(1,2),(2,1),(0,1,2),(2,1,0)):
        all_transforms={0:(0,2,[literal(0,13,0)]*6),1:(1,2,cols),2:(2,0,[])}
        yield 'ordered-'+'-'.join(map(str,order)),with_transforms(w,h,[all_transforms[k] for k in order],literal_grid(w,h))
    for colors,shift in ((1,3),(2,3),(3,2),(4,2),(5,1),(16,1),(17,0),(256,0)):
        reduced=(w+(1<<shift)-1)>>shift
        # This pattern deliberately references entries beyond the declared palette.
        pal=literal_grid(colors,1)
        packed=[literal(17,(x+17*y)*83%256,98) for y in range(h) for x in range(reduced)]
        yield f'indices-{colors}',with_transforms(w,h,[(3,0,pal)],packed)
    # Tiled groups 0, 2 and 1 are selected on different tiles, with group 3
    # on both rows and the copy tokens of a real file allowed to span tiles.
    b=Bits();b.put(0,1);b.put(0,1);b.put(1,1);b.put(0,3)
    ids=(0,2,1,3,0,3);entropy(b,[literal(0,i,0) for i in ids])
    for i in range(4): group(b,[literal(25*i,59*i,31*i)])
    yield 'spatial-four-groups',packet(b,9,8)
    far=literal_grid(16,9)
    tokens=far+[('copy',(1,d)) for d in range(1,121)]+[('copy',(8,121))]
    yield 'all-120-plane-offsets',direct(tokens,16,17)
    # Exercise both the minimum and maximum successful extended lengths and
    # all 40 distance prefixes, including linear distances over 3/4M pixels.
    tokens=[literal(51,70,25),literal(13,33,97)];count=2
    for code in range(24):
        n=code+1 if code<4 else ((2+(code&1))<<((code-2)//2))+1
        for length in {n,n+(1<<max(0,(code-2)//2))-1}:
            tokens.append(('copy',(length,2)));count+=length
    while count<790000:
        tokens.append(('copy',(4096,2)));count+=4096
    for code in range(40):
        dist=code+1 if code<4 else ((2+(code&1))<<((code-2)//2))+1
        tokens.append(('copy',(1,dist)));count+=1
    tail=(-count)%1024
    if tail: tokens.append(('copy',(tail,2)));count+=tail
    yield 'all-length-and-distance-prefixes',direct(tokens,1024,count//1024)
    for bits in (1,2,7,11):
        color=(201,122,89,128);r,g,blue,a=color
        key=(((((a<<24)|(r<<16)|(g<<8)|blue)*0x1e35a7bd)&0xffffffff)>>(32-bits))
        tokens=[('cache',0),literal(*color),('copy',(5,2)),('cache',key)]
        yield f'cache-{bits}',direct(tokens,8,1,bits)
    b=Bits();b.put(0,1);b.put(0,1);b.put(0,1)
    simple(b,[140,7])
    for s in (9,13,255,0): simple(b,[s])
    for i in (0,1,0,1): b.put(i,1)
    yield 'reversed-simple-pair',packet(b,4,1)


def malformed():
    def wrap(seq,w=2,h=2):
        b=Bits()
        for n,width in seq: b.put(n,width)
        return packet(b,w,h)
    for n in (0,12,15):
        yield f'cache-width-{n}',wrap([(0,1),(1,1),(n,4)])
    yield 'duplicate-transform',wrap([(1,1),(2,2),(1,1),(2,2)])
    yield 'incomplete-transform-map',wrap([(1,1),(0,2),(7,3)])
    yield 'incomplete-palette',wrap([(1,1),(3,2),(255,8)])
    yield 'unknown-interior-predictor',with_transforms(3,3,[(0,2,[literal(0,14,0)])],literal_grid(3,3))
    yield 'copy-before-first-pixel',direct([('copy',(4,2))],2,2)
    yield 'copy-before-history',direct([literal(0,1,2),('copy',(3,124))],2,2)
    yield 'copy-past-last-pixel',direct([literal(1,2,3),('copy',(4,2))],2,2)
    for name,lengths in [('oversubscribed',{0:1,1:1,2:1}),('incomplete',{0:2,1:2}),('empty',{})]:
        b=Bits();b.put(0,3)
        if lengths: normal(b,lengths)
        else:
            b.put(0,1);b.put(0,4)
            for _ in range(4): b.put(0,3)
        for s in (0,0,255,0): simple(b,[s])
        yield 'huffman-'+name,packet(b,2,2)
    b=Bits();b.put(0,3)
    for s in (0,0,0,255,40): simple(b,[s])
    yield 'distance-simple-range',packet(b,2,2)
    b=Bits();b.put(0,1);b.put(0,1);b.put(1,1);b.put(0,3)
    entropy(b,[literal(255,255,0)])
    yield 'missing-65536-groups',packet(b,2,2)
    b=Bits();b.put(0,3);b.put(0,1);b.put(0,4)
    for s in (17,18,0,1): b.put(int(s==18),3)
    b.put(0,1)
    for _ in range(3): b.put(127,7)
    yield 'zero-repeat-overrun',packet(b,2,2)
    good=with_transforms(9,7,[(0,2,[literal(0,4,0)]*6)],literal_grid(9,7))
    body=good[20:20+int.from_bytes(good[16:20],'little')]
    for length in (6,9,len(body)//2,len(body)-6):
        yield 'entropy-prefix-'+str(length),riff([riff_chunk(b'VP8L',body[:length])])
