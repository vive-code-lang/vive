"""Build DSF channel blocks and WSD containers from known one-bit audio."""
import struct


def planes(channels, length):
    return [bytes((i * 29 + ch * 79 + (i >> 3)) & 255 for i in range(length)) for ch in range(channels)]


def dsf(channels=2, length=35, block=16, order=1, layout=2, tags=b""):
    audio = planes(channels, length)
    pieces, payload = [], bytearray()
    for start in range(0, length, block):
        group = [row[start:start + block] for row in audio]
        pieces.append(b"".join(group))
        for row in group:
            payload.extend(row.ljust(block, b"\xa5"))
    fmt = b"fmt " + struct.pack("<Q6IQ2I", 52, 1, 0, layout, channels, 2822400, order, length * 8, block, 0)
    data = b"data" + struct.pack("<Q", 12 + len(payload)) + payload
    size = 28 + len(fmt) + len(data)
    header = b"DSD " + struct.pack("<QQQ", 28, size + len(tags), size if tags else 0)
    return header + fmt + data + tags, b"".join(pieces)


def id3():
    def frame(name, payload):
        return name + struct.pack(">I", len(payload)) + b"\0\0" + payload
    title = frame(b"TIT2", b"\x03DSF source title")
    image = (b"\0image/png\0\x03\0" +
             bytes.fromhex("89504e470d0a1a0a0000000d4948445200000001000000010802000000907753de"
                           "0000000c4944415408d763f8cfc000000301010018dd8db00000000049454e44ae426082"))
    chapter = b"chapter-1\0" + struct.pack(">IIII", 0, 1, 0xffffffff, 0xffffffff)
    body = title + frame(b"APIC", image) + frame(b"CHAP", chapter + frame(b"TIT2", b"\x03Opening"))
    size = bytes((len(body) >> shift) & 127 for shift in (21, 14, 7, 0))
    return b"ID3\x03\0\0" + size + body


def wsd(audio=None, channels=2, rate=2822400, version=16, assignment=0x44000000,
        text=128, start=2048, emphasis=0, metadata=()):
    if audio is None:
        audio = b"".join(bytes(row) for row in zip(*planes(channels,1101))) if channels else b""
    content = bytearray(max(2048,start))
    content[:4] = b"1bit"
    content[8] = version
    struct.pack_into(">II",content,20,text,start)
    struct.pack_into(">II",content,32,0x00123405,rate)
    content[44] = channels
    struct.pack_into(">I",content,48,assignment)
    struct.pack_into(">I",content,68,emphasis)
    pos = 128 if version < 16 else text
    if 76 <= pos <= len(content) - 1760:
        for i,size in enumerate((128,128,128,128,128,32,32,32,512,512)):
            value = metadata[i] if i < len(metadata) else b""
            content[pos:pos + size] = value.ljust(size,b" ")
            pos += size
    return bytes(content[:2048 if version < 16 else start]) + audio, audio


def cases():
    rows = {}
    def add(fmt, name, payload, expected=None):
        rows[fmt, name] = payload, expected

    for channels, layout in ((1,1),(2,2),(3,3),(4,4),(4,5),(5,6),(6,7),(2,0),(2,42)):
        for order in (1,8):
            add("dsf", f"layout-{layout}-order-{order}", *dsf(channels,37,16,order,layout))
    for n in (1,15,16,17,32,97):
        add("dsf", f"tail-{n}", *dsf(length=n))
    add("dsf", "id3-picture-chapter", *dsf(tags=id3()))
    original, _ = dsf()
    for name, at, spec, variants in (
            ("magic",0,"<I",(0,)), ("dsd-size",4,"<Q",(27,29)), ("fmt",28,"<I",(0,)),
            ("fmt-size",32,"<Q",(0,51,53)), ("version",40,"<I",(0,2)), ("identifier",44,"<I",(3,)),
            ("channels",52,"<I",(0,1,3)), ("rate",56,"<I",(0,1,7,8,9)), ("order",60,"<I",(0,2,7,9)),
            ("samples",64,"<Q",(0,8,152,257,32000,2**64-1)), ("align",72,"<I",(0,1,7,2**30,2**32-1)),
            ("data-tag",80,"<I",(0,)), ("data-size",84,"<Q",(0,11,12,13,29,47,59,77,108,109,2**32+100)),
            ("id3-offset",20,"<Q",(1,24,70,10000))):
        for value in variants:
            buf = bytearray(original)
            struct.pack_into(spec,buf,at,value)
            add("dsf",f"{name}-{value}",bytes(buf))
    for n in (1,4,12,27,36,52,63,71,79,87,92,93,148,177,183):
        add("dsf",f"cut-{n}",original[:n])
    for name, opts in (
            ("stereo",{}), ("old",{"version":0}), ("fixed-old",{"version":15,"text":300,"start":2400}),
            ("new-offset",{"version":32,"text":192,"start":3072}), ("unspecified",{"assignment":1}),
            ("right-rear",{"channels":1,"assignment":4}), ("back-center",{"channels":1,"assignment":16}),
            ("front-centers",{"channels":3,"assignment":(1<<27)|(1<<28)|(1<<29)}),
            ("speakers",{"channels":6,"assignment":(1<<30)|(1<<26)|(1<<6)|(1<<2)|(1<<24)|(1<<28)}),
            ("reserved-bits",{"emphasis":2,"assignment":(1<<3)|(1<<5)|(1<<17)|(1<<30)|(1<<26)}),
            ("no-mask",{"assignment":0}), ("tags",{"metadata":(b"Title",b" ",b"Writer",b"A\0B",b"Album",b"Genre",b"Date",b"Room",b"Notes",b"User")}),
            ("missing-text",{"text":100000}), ("no-channels",{"channels":0}), ("zero-rate",{"rate":0})):
        src,expected = wsd(**opts)
        add("wsd",name,src,expected if opts.get("channels",2) and opts.get("rate",2822400) else None)
    raw,_ = wsd()
    for name,at,value in (("bad-magic",0,0),("bad-text-offset",20,7),("bad-data-offset",24,64),
                          ("beyond",24,100000),("low-channels-zero",44,0x10000000)):
        buf=bytearray(raw)
        struct.pack_into(">I",buf,at,value)
        add("wsd",name,bytes(buf))
    for n in (1,8,20,28,36,40,44,45,52,72,128,133,700,1300,2047,2051):
        add("wsd",f"cut-{n}",raw[:n])
    return rows
