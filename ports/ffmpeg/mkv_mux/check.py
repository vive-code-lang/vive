"""Compile the checked Matroska wire operations and probe their boundaries."""
import argparse
import ctypes as C
import json
from pathlib import Path
import struct
import subprocess

HERE = Path(__file__).resolve().parent
WORD = C.c_uint64
WORDS = C.POINTER(WORD)
BYTES = C.POINTER(C.c_uint8)
SIZE = C.c_size_t
MASK = (1 << 64) - 1


def build(native, runtime, cc, work):
    units = []
    for source, name in (("tests/wire", "mkv_wire_probe"), ("header", "mkv_header"),
                         ("block", "mkv_block_prefix"), ("block", "mkv_cluster"),
                         ("tags", "mkv_duration_tag"), ("tags", "mkv_tags"),
                         ("position", "ebml_payload_offset"),
                         ("policy", "mkv_cluster_plan"), ("policy", "mkv_next"),
                         ("policy", "mkv_end_tick"), ("policy", "mkv_duration_patch")):
        unit = work / (name + ".c")
        with unit.open("wb") as stream:
            subprocess.run([native, "export", HERE / (source + ".vive"), name, "vive_" + name],
                           stdout=stream, check=True)
        units.append(unit)
    library = work / "wire.so"
    subprocess.run([cc, "-O2", "-fPIC", "-shared", "-I", runtime, *units, "-o", library], check=True)
    return C.CDLL(str(library))


def entry(library, name, args):
    function = getattr(library, "vive_" + name)
    function.argtypes = args
    function.restype = C.c_bool
    return function


def vint(data, at):
    width = 9 - data[at].bit_length()
    assert 1 <= width <= 8 and at + width <= len(data)
    number = int.from_bytes(data[at:at+width], "big")
    return number & ((1 << (7*width)) - 1), at+width


def wire(library):
    probe = entry(library, "mkv_wire_probe", [BYTES, SIZE, WORD, WORD, WORD, WORDS])
    count = 0
    def trial(kind, value, width, expected):
        nonlocal count
        count += 1
        for cap in ({8, len(expected), max(0, len(expected)-1)} if expected else {8}):
            data = (C.c_uint8 * 10)(*([0xa5]*10))
            used = WORD(0xf00d)
            ok = probe(C.cast(C.byref(data, 1), BYTES), cap, kind, value, width, C.byref(used))
            assert ok == (expected is not None and cap >= len(expected)), (kind, value, width, cap)
            assert data[0] == 0xa5 and bytes(data[1+cap:]) == bytes([0xa5])*(9-cap)
            if ok:
                assert used.value == len(expected) and bytes(data[1:1+used.value]) == expected
            else:
                assert used.value == 0xf00d
    for width in range(1, 9):
        top = (1 << (7*width)) - 1
        for value in (0, top-1, top):
            trial(1, value, width, ((1 << (7*width)) | value).to_bytes(width, "big"))
        trial(1, top+1, width, None)
        trial(2, 0, width, ((1 << (7*width)) | top).to_bytes(width, "big"))
        for value in (top-1, top, top+1):
            actual = next((n for n in range(1, 9) if value < (1 << (7*n))-1), None)
            trial(0, value, 0, None if actual is None else ((1 << (7*actual)) | value).to_bytes(actual, "big"))
    for value in (0x80, 0x81, 0xec, 0xfe, 0x407f, 0x42f7, 0x203fff, 0x1654ae6b):
        trial(3, value, 0, value.to_bytes((value.bit_length()+7)//8, "big"))
    for value in (0, 0x7f, 0xff, 0x407e, 0x7fff, 0x203ffe, 0x3fffff, 0x1fffffff):
        trial(3, value, 0, None)
    duration = entry(library, "mkv_duration_patch", [BYTES, SIZE, WORD, WORDS])
    for ticks in (0, 1, 375, (1<<52)-1, (1<<53)+1, (1<<53)+3, MASK):
        data = (C.c_uint8 * 11)(); used = WORD()
        assert duration(data, len(data), ticks, C.byref(used)) and used.value == 11
        assert bytes(data) == bytes.fromhex("448988") + struct.pack(">d", float(ticks))
    return count


def tags(library):
    duration = entry(library, "mkv_duration_tag", [BYTES, SIZE, WORD, WORDS])
    for ticks in (0, 1, 59_999, 60_000, 3_600_000, 360_000_001, (1 << 63) - 1):
        millis = ticks % 1000
        seconds, minutes, hours = ticks // 1000 % 60, ticks // 60_000 % 60, ticks // 3_600_000
        value = f"{hours:02}:{minutes:02}:{seconds:02}.{millis:03}000000".encode()
        dst = (C.c_uint8 * 49)()
        used = WORD(91)
        assert not duration(dst, 48, ticks, C.byref(used)) and used.value == 91
        assert duration(dst, 49, ticks, C.byref(used)) and used.value == 49
        assert bytes(dst) == bytes.fromhex("67c8ae45a388") + b"DURATION" + bytes.fromhex("4487a0") + value.ljust(32, b"\0")
    write = entry(library, "mkv_tags", [BYTES,SIZE,BYTES,SIZE,BYTES,SIZE,BYTES,SIZE,WORD,WORDS,WORDS,WORDS])
    for seek in (0, 1):
        dst = (C.c_uint8 * 512)()
        used, video, audio = WORD(), WORD(), WORD()
        assert write(dst,len(dst),None,0,None,0,None,0,seek,C.byref(used),C.byref(video),C.byref(audio))
        assert bytes(dst[:used.value]).count(b"Vive") == 1
        if seek:
            for pos in (video.value, audio.value):
                assert bytes(dst[pos:pos+49]) == bytes.fromhex("ecaf") + bytes(47)
        else:
            assert video.value == audio.value == 0


def positions(library):
    offset = entry(library, "ebml_payload_offset", [WORD, WORD, WORDS])
    for field in (0, 1, 127, 1 << 53, MASK-9, MASK-8, MASK-7, MASK):
        for target in {0, field, min(field+7, MASK), min(field+8, MASK), MASK}:
            out = WORD(0xf00d)
            admitted = target >= field+8
            assert offset(field, target, C.byref(out)) == admitted
            assert out.value == (target-field-8 if admitted else 0xf00d)


def lace_sizes(data, pos, count, mode, total):
    if mode == 0:
        return [total], pos
    assert data[pos]+1 == count
    pos += 1
    if mode == 2:
        return [total//count]*count, pos
    lengths = []
    for i in range(count-1):
        if mode == 1:
            length = 0
            while data[pos] == 255:
                length += 255
                pos += 1
            length += data[pos]
            pos += 1
        else:
            value, after = vint(data, pos)
            length = value if not i else lengths[-1]+value-((1 << (7*(after-pos)-1))-1)
            pos = after
        lengths.append(length)
    return lengths+[total-sum(lengths)], pos


def blocks(library):
    prefix = entry(library, "mkv_block_prefix", [BYTES, SIZE, WORDS, SIZE, *([WORD]*5), WORDS])
    def prefix_for(mode, sizes, pts=32, base=35, track=2, key=1, ok=True):
        dst = (C.c_uint8*4096)(); values = (WORD*len(sizes))(*sizes); count = WORD(12345)
        success = prefix(dst, len(dst), values, len(values), track, pts, base, key, mode, C.byref(count))
        assert success == ok, (mode, sizes[:4], pts, base)
        if not ok:
            assert count.value == 12345
            return None
        data = bytes(dst[:count.value])
        assert data[0] == 0xa3
        element_size, at = vint(data, 1)
        assert element_size == len(data)-at+sum(sizes)
        track_no, at = vint(data, at)
        assert track_no == track and int.from_bytes(data[at:at+2], "big", signed=True) == pts-base
        assert data[at+2] == key*128 + mode*2
        decoded, end = lace_sizes(data, at+3, len(sizes), mode, sum(sizes))
        assert decoded == sizes and end == len(data)
        return data
    for time, base in ((0, 32768), (32767, 0), (-1, 0), (50, 49)):
        prefix_for(0, [7], time, base)
    for mode, sizes in ((1, [0, 2, 4]), (1, [255, 510, 2]), (1, [2]*256),
                        (2, [6]*256), (3, [800, 500, 1000]), (3, [127,191,128,3]),
                        (3, [1,16384,2,0]), (3, [2]*256)):
        prefix_for(mode, sizes)
    for mode, sizes in ((0, []), (0, [1,2]), (1,[1]), (2,[1,2]), (3,[1]*257),
                        (4,[2,2]), (0,[(1<<56)-2])):
        prefix_for(mode, sizes, ok=False)
    for time, base in ((32768,0), (-32769,0), (0,32769), (-(1<<63),(1<<63)-1)):
        prefix_for(0,[1],time,base,ok=False)
    prefix_for(0,[1],track=0,ok=False)
    return prefix_for


def scheduling(library):
    choose = entry(library, "mkv_next", [*([WORD]*7), WORDS])
    examples = [((1,1,0,0,42,42,42),1), ((1,1,0,0,5,-1,5),2),
                ((1,0,0,0,-42,0,-42),0), ((1,0,0,1,-42,0,-42),1),
                ((0,1,0,0,0,31,10031),0), ((0,1,0,0,0,31,10032),2),
                ((0,0,1,0,0,0,0),0), ((0,0,1,1,0,0,0),3)]
    for args, expected in examples:
        out = WORD()
        assert choose(*args,C.byref(out)) and out.value == expected
    plan = entry(library,"mkv_cluster_plan",[*([WORD]*6), WORDS, WORDS])
    for args, expected in [((0,0,0,7,1,0),(1,7)), ((1,100,99,95,0,0),(0,100)),
                           ((1,100,4097,101,1,0),(1,101)), ((1,100,32769,101,0,0),(1,101)),
                           ((1,100,32769,101,0,1),(0,100)), ((1,0,99,32768,0,1),(1,32768))]:
        fresh, base = WORD(), WORD()
        assert plan(*args,C.byref(fresh),C.byref(base)) and (fresh.value,base.value)==expected
    endpoint = entry(library,"mkv_end_tick",[*([WORD]*3), WORDS])
    for args, expected in [((10,-3,2),10),((0,-3,9),6),((333,342,33),375)]:
        out=WORD()
        assert endpoint(*args,C.byref(out)) and out.value==expected


def stock_laces(library, prefix, stock, work):
    header = entry(library,"mkv_header",[BYTES,SIZE,BYTES,SIZE,BYTES,SIZE,*([WORD]*8),*([WORDS]*6)])
    cluster = entry(library,"mkv_cluster",[BYTES,SIZE,WORD,WORDS,WORDS])
    dst=(C.c_uint8*2048)(); written, segment, duration=WORD(),WORD(),WORD()
    size_at, seek, info, tracks = WORD(), WORD(), WORD(), WORD()
    outputs = [C.byref(value) for value in (written, segment, duration, seek, info, tracks)]
    for bad_uid in (bytes(15), bytes(16)):
        uid = (C.c_uint8 * len(bad_uid)).from_buffer_copy(bad_uid)
        assert not header(dst,len(dst),uid,len(uid),None,0,16,16,25,1,0,0,0,1,
                          *outputs)
    assert header(dst,len(dst),None,0,None,0,16,16,25,1,0,0,0,1,
                  *outputs)
    initial=bytes(dst[:written.value])
    assert cluster(dst,len(dst),0,C.byref(written),C.byref(size_at))
    assert bytes(dst[size_at.value:size_at.value+8]) == b"\x01"+b"\xff"*7
    initial+=bytes(dst[:written.value])
    cases = [(1,[256,510,4]),(2,[6,6,6]),(3,[800,500,1000])]
    for mode,sizes in cases:
        payload=bytes((i*13+7)&255 for i in range(sum(sizes)))
        file=work/f"lace-{mode}.mkv"
        file.write_bytes(initial+prefix(mode,sizes,0,0)+payload)
        info=json.loads(subprocess.check_output([stock/"ffprobe","-v","error","-select_streams","a:0",
                         "-show_packets","-show_entries","packet=size","-of","json",file]))
        assert [int(p["size"]) for p in info["packets"]] == sizes
        decoded=subprocess.check_output([stock/"ffmpeg","-v","error","-i",file,"-map","0:a:0",
                                        "-f","s16le","pipe:1"])
        assert decoded == payload


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("native","runtime","work","stock-build"):
        parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--cc",default="cc")
    args=parser.parse_args()
    args.work.mkdir(parents=True,exist_ok=True)
    lib=build(args.native.resolve(),args.runtime.resolve(),args.cc,args.work.resolve())
    count=wire(lib); prefix=blocks(lib); scheduling(lib); tags(lib); positions(lib)
    stock_laces(lib,prefix,args.stock_build.resolve(),args.work.resolve())
    print(f"{count} VINT/ID cases, signed timestamps, interleaving, three pinned FFmpeg lace readbacks")
