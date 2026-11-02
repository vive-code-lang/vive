"""Encode the original Luckynight excerpt and read the publisher's HVQM2 records."""
import struct
import wave


def audio(path):
    with wave.open(str(path),"rb") as recording:
        recording.setpos(4096)
        return list(struct.iter_unpack("<hh",recording.readframes(4096)))


def step(kind,table,state,nibble):
    sample,index=state
    amplitude=table[index]
    q=nibble&7
    if kind=="mtf":
        sample=(sample+amplitude*(2*nibble-15))>>4
        index+=(8,6,4,2,-1,-1,-1,-1,-1,-1,-1,-1,2,4,6,8)[nibble]
    else:
        if kind in ("hvqm4","hvqm2"):
            delta=(amplitude>>3)+(amplitude>>2 if q&1 else 0)+(amplitude>>1 if q&2 else 0)+(amplitude if q&4 else 0)
        else:
            delta=((2*q+1)*amplitude)>>3
        sample+=-delta if nibble&8 else delta
        index+=-1 if q<4 else 2*(q-3)
    return max(-32768,min(32767,sample)),max(0,min(88,index))


def encode(kind,table,channels,frames,block):
    states=[(0,0)]*channels
    packets=[]
    pcm=bytearray()
    for at in range(0,len(frames)-block+1,block):
        if kind=="magix":
            states=[(0,0)]*channels
        codes=[[] for _ in states]
        for frame in frames[at:at+block]:
            for c in range(channels):
                possibilities=[step(kind,table,states[c],n) for n in range(16)]
                n=min(range(16),key=lambda x:abs(possibilities[x][0]-frame[c%2]))
                states[c]=possibilities[n]
                codes[c].append(n)
                pcm.extend(struct.pack("<h",states[c][0]))
        if kind in ("dat4","mtf"):
            packed=[bytes(a*16+b for a,b in zip(row[::2],row[1::2])) for row in codes]
            if kind=="dat4":
                packet=b"".join(struct.pack("<I",0xbada0000+c)+data for c,data in enumerate(packed))
            else:
                packet=bytes(x for pair in zip(*packed) for x in pair)
        elif kind=="magix":
            words=[sum(codes[c][start+n]<<(4*n) for n in range(8)) for start in range(0,block,8) for c in range(2)]
            packet=bytes(8)+struct.pack("<"+"I"*len(words),*words)
        else:
            ordered=[n for pair in zip(*codes) for n in pair]
            packet=struct.pack(">HI",2,block)+bytes(a|b<<4 for a,b in zip(ordered[::2],ordered[1::2]))
        packets.append(packet)
    return packets,bytes(pcm)


def hvqm2(path,table):
    raw=path.read_bytes()
    channels=raw[45]
    offset=60
    packets=[]
    pcm=bytearray()
    states=[(0,0)]*channels
    while offset<len(raw):
        tag,form,size=struct.unpack_from(">HHI",raw,offset)
        packet=struct.pack(">H",form)+raw[offset+8:offset+8+size]
        offset+=8+size
        if tag:
            continue
        packets.append(packet)
        n=struct.unpack_from(">I",packet,2)[0]*channels
        pos=6
        if form==0:
            for c in range(channels):
                header=struct.unpack_from(">H",packet,pos)[0]
                pos+=2
                value=header&0xff80
                states[c]=(value-65536 if value&32768 else value,min(header&127,88))
                pcm.extend(struct.pack("<h",states[c][0]))
            n-=channels
        for i in range(n):
            q=(packet[pos+i//2]>>(4 if i%2==0 else 0))&15
            channel=(1-i%2) if channels==2 else 0
            states[channel]=step("hvqm2",table,states[channel],q)
            pcm.extend(struct.pack("<h",states[channel][0]))
    return packets,bytes(pcm)


def tape(packets):
    return b"".join(struct.pack("<I",len(p))+p for p in packets)


def container(kind,channels,packets):
    body=b"".join(packets)
    if kind=="mtf":
        return b"FWSE"+struct.pack("<6I",2,28+len(body),28,channels,len(packets)*56,32000)+body
    header=bytearray(0x800)
    header[:4]=b"MUSX"
    struct.pack_into("<I",header,8,10)
    header[16:20]=b"PS3_"
    header[64:68]=b"DAT4"
    struct.pack_into("<II",header,72,channels,32000)
    return bytes(header)+body
