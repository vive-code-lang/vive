"""Small independently assembled TAK frames for public decoder comparisons."""
from dataclasses import dataclass


class Bits:
    def __init__(self):
        self.data = bytearray()
        self.n = 0

    def put(self, value, width):
        for i in range(width):
            if not (self.n & 7):
                self.data.append(0)
            self.data[-1] |= ((value >> i) & 1) << (self.n & 7)
            self.n += 1


def checksum(data):
    crc = 0xb704ce
    for byte in data:
        crc ^= byte << 16
        for _ in range(8):
            crc = ((crc << 1) ^ (0x864cfb if crc >> 23 else 0)) & 0xffffff
    return bytes(data) + crc.to_bytes(3, "little")


def header(*, samples, depth=16, channels=1, codec=2, rate=44100, kind=0, frame=0,
           info=True, flags=0, size_code=4, layout=()):
    b=Bits()
    b.put(0xa0ff,16)
    b.put(flags | 1 | (2 if info else 0),3)
    b.put(frame,21)
    b.put(samples-1,14)
    b.put(0,2)
    if info:
        b.put(codec,6); b.put(0,4)
        b.put(size_code,4); b.put(samples,35)
        b.put(kind,3); b.put(rate-6000,18); b.put(depth-8,5); b.put(channels-1,4)
        b.put(bool(layout),1)
        if layout:
            b.put(depth-1,5); b.put(1,1)
            for channel in layout: b.put(channel,6)
        b.put(0,6)
    return checksum(b.data)


def frame(body, **options):
    return header(**options) + checksum(body.data)


def escape4(b,n):
    b.put(n != 0,1)
    if n: b.put(n-1,4)


def raw(n, depth, channels, *, info=True):
    b=Bits()
    for ch in range(channels):
        for i in range(n): b.put((i*257-ch*91) ^ (i << (depth-3)), depth)
    return frame(b,samples=n,channels=channels,codec=2 if channels<=2 else 4,depth=depth,info=info)


def runs(b, mode, count, seed=0, variant="ordinary"):
    """Emit selected prefix families. Include each long-escape tag and its delimiter."""
    if not mode: return
    if mode<=4: width,escape,tail=((1,1,3),(2,3,7),(3,5,14),(3,3,13))[mode-1]
    else:
        exp=(mode-5)//2
        width=4+exp
        escape=(11 if mode%2 else 6) << exp
        tail=(28 if mode%2 else 26) << exp
    for i in range(count):
        n=(i+seed)%9
        if variant=="ordinary" or n==0:
            b.put((i*17+seed)%escape,width)
            continue
        x=(1<<width)-1 if n>=4 else escape
        b.put(x,width)
        b.put(n!=1,1)
        if n==1 or x+(1<<width)<tail:continue
        unary={4:0,5:1,6:8,7:9,8:9}.get(n,2)
        b.put(0,unary)
        if unary<9:
            b.put(1,1)
        elif n==7:
            b.put(3,3);b.put(5,3)
        else:
            b.put(7,3);b.put(22,5);b.put(0x103a,29)


def partitioned(b,n,unit):
    partitions, tail = divmod(n,unit)
    if tail < unit//2:
        tail += unit
    else:
        partitions += 1
    b.put(1,1); b.put(11,6)
    modes=[11]
    for i in range(1,partitions):
        code=(i-1)%7
        b.put(0,code)
        if code<6:b.put(1,1)
        if code==6:
            mode=8+i%7;b.put(mode,6)
        elif code>=3:
            sign=i%2;b.put(sign,1)
            mode=modes[-1]+(1-2*sign)*(code-1)
        else:
            mode=modes[-1]+(0,-1,1)[code]
        modes.append(mode)
    for i,mode in enumerate(modes):
        runs(b,mode,tail if i+1==partitions else unit,i)


def residual(b,n,mode,seed=0,variant="ordinary"):
    b.put(0,1);b.put(mode,6);runs(b,mode,n,seed,variant)


ORDERS=(4,8,12,16,24,32,48,64,80,96,128,160,192,224,256,0)


@dataclass
class Predictor:
    index:int
    shift:int=0
    quant:int=10
    warm:int=1
    reuse:bool=False

    def write(self,b,n,prev,seed):
        b.put(1,1);b.put(self.index,4)
        order=ORDERS[self.index]
        if prev:b.put(self.reuse,1)
        if not self.reuse:
            b.put(self.warm,2)
            residual(b,order,3,seed)
        escape4(b,self.shift)
        size=6+(self.index & 1)
        b.put(size-6,1);b.put(self.quant!=10,1)
        if self.quant!=10:b.put(9-self.quant,3)
        for i in range(max(order,4)):
            if i<2:
                b.put((i*13+7)*(-1 if (i+seed)&1 else 1),10)
            else:
                if i==4:
                    b.put(1,1)
                if i>=4 and i%4==0:
                    reduce=(i//4)%4;b.put(reduce,2)
                width=size if i<4 else size-1-reduce
                b.put((i*7+3)*(-1 if (i+seed)&1 else 1),width)
        residual(b,n-(0 if self.reuse else order),3,seed+1)


def channel(b,n,depth,*,mode=3,lpc=0,shift=0,seed=1,subframes=(),scale=176,variant="ordinary"):
    escape4(b,shift);b.put(seed*17-94,depth-shift);b.put(lpc,2)
    subs=subframes or ((0,None),)
    b.put(len(subs)-1,3)
    for cut,_ in subs[:-1]:b.put(cut,6)
    prev=start=0
    for i,(cut,predictor) in enumerate(subs):
        stop=cut*scale if i+1<len(subs) else n-1
        length=stop-start
        if predictor is None:
            b.put(0,1);residual(b,length,mode,seed+i,variant)
        else:
            predictor.write(b,length,prev,seed+i)
        prev,start=length,stop


def pair(b, mode, *, wide=False, ends=0, shift=0):
    if mode in (4,5):
        escape4(b,shift)
        b.put(-193,10)
    elif mode>=6:
        escape4(b,shift);b.put(wide,1);b.put(ends & 1,1);b.put(ends>>1,1)
        for i in range(16 if wide else 8):
            if i%4==0:
                cut=(i//4+3)%8;b.put(cut,3)
            b.put(447-i*67,14-cut)


def encoded(n=580,channels=1,depth=16,codec=2,stereo=0,params=None,rows=None,pair_params=None,rate=44100):
    b=Bits();opts=params or {};which=rows
    if codec==4:
        b.put(rows is not None,1)
        if rows is not None:
            b.put(len(rows)-1,4)
            for ch,idx,ref in rows:
                b.put(ch,4);b.put(idx is not None,1)
                if idx is not None:b.put(idx,2);b.put(ref,4)
        else:
            which=[(ch,None,None) for ch in range(channels)]
    else:which=[(ch,None,None) for ch in range(channels)]
    scale=(((rate+511)//512+3)&~3)*2
    def one(ch):
        channel(b,n,depth,scale=scale,**dict({"seed":ch+4},**opts.get(ch,{})))
    for ch,idx,ref in which:
        if idx==1:one(ref)
        one(ch)
        if idx is not None:
            pair(b,(1,3,4,6)[idx],**(pair_params or {}))
    if codec==2 and channels==2:
        b.put(0,1);b.put(stereo,3)
        pair(b,stereo,**(pair_params or {}))
    return frame(b,samples=n,depth=depth,channels=channels,codec=codec,rate=rate)


def corpus():
    for n in (1,7,15):
        for depth in (8,16,24):
            for ch in (1,2,6):
                yield f"raw-{n}-{depth}-{ch}",depth,[raw(n,depth,ch)]
    for m in range(51):
        yield f"entropy-{m}",24,[encoded(n=33,depth=24,params={0:dict(mode=m,variant="escapes")})]
    for order in range(16):
        n=1300
        pred=Predictor(order,shift=order%5,quant=10-order%8,warm=order%3)
        yield f"predict-{ORDERS[order]}",24,[encoded(n=n,depth=24,params={0:dict(lpc=order%4,shift=order%7,subframes=((0,pred),))})]
    for first,reuse in ((4,False),(12,True),(14,True)):
        params={0:dict(subframes=((3,Predictor(first)),(0,Predictor(first,reuse=reuse))))}
        yield f"subframes-{first}-{int(reuse)}",16,[encoded(n=1121,params=params)]
    for m in range(8):
        for flags in range(4 if m>=6 else 1):
            for width in range(2 if m>=6 else 1):
                yield f"stereo-{m}-{flags}-{width}",24,[encoded(channels=2,depth=24,stereo=m,
                    params={0:dict(lpc=2),1:dict(lpc=1,shift=2)},pair_params=dict(ends=flags,wide=width,shift=3))]
    for ch in range(1,7):
        yield f"multichannel-{ch}",16,[encoded(channels=ch,codec=4)]
    rows=[(1,1,0),(2,0,1),(3,2,0),(4,3,1),(5,2,3)]
    yield "multichannel-plan",24,[encoded(channels=6,codec=4,depth=24,rows=rows,pair_params=dict(wide=1,ends=3,shift=4))]
    for rate in (6000,11024,11025,22049,22050,44099,44100,192000):
        base=(((rate+511)//512)+3)&~3
        unit=base << (3 if rate<11025 else 2 if rate<22050 else 1 if rate<44100 else 0)
        for remainder in (0,unit//2-1,unit//2,unit-1):
            n=unit*9+remainder+1
            b=Bits()
            escape4(b,0);b.put(77,16);b.put(2,2);b.put(0,3);b.put(0,1)
            partitioned(b,n-1,unit)
            yield f"partitions-{rate}-{remainder}",16,[frame(b,samples=n,rate=rate,size_code=7)]
    # Failure points after allocation, including escaped entropy, predictor history,
    # and multichannel plans that reference a plane before its data arrives.
    for label in ("shift","warm-order","warm-lpc","quant","long-code","segment","partition","subframe","plan-count","plan-range","plan-duplicate","plan-self","plan-unseen","plan-ref"):
        b=Bits();multi=label.startswith("plan-")
        if multi:
            b.put(1,1);b.put(2 if label=="plan-count" else 1 if label=="plan-duplicate" else 0,4)
            b.put(2 if label=="plan-range" else 0,4)
            b.put(label in ("plan-self","plan-unseen","plan-ref"),1)
            if label in ("plan-self","plan-unseen","plan-ref"):
                b.put(1 if label=="plan-self" else 0,2)
                b.put(2 if label=="plan-ref" else 0 if label=="plan-self" else 1,4)
            if label=="plan-duplicate":b.put(0,4)
        else:
            escape4(b,16 if label=="shift" else 0)
            b.put(123,16);b.put(0,2)
            b.put(1 if label=="subframe" else 0,3)
            if label=="subframe":b.put(0,6)
            if label in ("warm-order","warm-lpc","quant"):
                b.put(1,1);b.put(14 if label=="warm-order" else 0,4)
                b.put(3 if label=="warm-lpc" else 0,2)
                if label=="quant":
                    residual(b,4,0);escape4(b,0);b.put(0,1);b.put(1,1);b.put(7,3)
            else:
                b.put(0,1);b.put(label=="partition",1)
                b.put(63 if label=="segment" else 1,6)
                if label=="long-code":
                    b.put(1,1);b.put(1,1);b.put(0,9);b.put(7,3);b.put(31,5)
        yield f"invalid-{label}",16,[frame(b,samples=20,channels=2 if multi else 1,codec=4 if multi else 2)]
    a=raw(3,16,2);b=raw(5,16,2,info=False);c=raw(1,24,1)
    yield "header-continuation",16,[a,b,c]
    for label,kwargs in (("codec",dict(codec=1)),("kind",dict(kind=1)),("channels",dict(codec=2,channels=5)),
                         ("too-many",dict(codec=4,channels=7)),("depth",dict(depth=17)),("metadata",dict(flags=4)),
                         ("size",dict(size_code=15))):
        yield "invalid-"+label,16,[header(samples=3,**kwargs)+bytes(10)]
    for n in (1,7,8,14,len(a)-3,len(a)-2,len(a)-1):
        yield "truncated-"+str(n),16,[a[:n]]
    damaged=bytearray(a);damaged[-1]^=1
    yield "payload-crc",16,[bytes(damaged),a]
    damaged=bytearray(a);damaged[1]^=1
    yield "sync",16,[bytes(damaged),a]
    damaged=bytearray(a);damaged[len(header(samples=3,channels=2))-1]^=1
    yield "header-crc",16,[bytes(damaged),a]
