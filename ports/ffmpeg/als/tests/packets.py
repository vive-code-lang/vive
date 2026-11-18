"""Exercise the ALS public decoder with authored AudioSpecificConfig and access units."""
import argparse
import errno
import json
from pathlib import Path
import re
import shlex
import struct
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
INVALID = -int.from_bytes(b"INDA", "little")
EOF = -int.from_bytes(b"EOF ", "little")
RATE, LENGTH = 48000, 16
CRCCHECK, CAREFUL, EXPLODE = 1, 1 << 16, 1 << 3


def pack(fields):
    bits = "".join(f"{value & ((1 << width)-1):0{width}b}" for value, width in fields)
    bits += "0" * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits)//8, "big")


def config(depth, order, total, *, big=False, distance=0, ra=0, checksum=None):
    channels = len(order)
    # Escape object type 36, sampling index 3, unspecified channel assignment,
    # and the ALS-specific alignment bits before the ALS identifier.
    asc = pack([(31, 5), (4, 6), (3, 4), (0, 4), (0, 5)])
    als = struct.pack(">4sIIH", b"ALS\0", RATE, total, channels-1)
    sorted_channels = order != list(range(channels))
    tail = [(0, 3), (depth//8-1, 3), (0, 1), (big, 1), (LENGTH-1, 16),
            (distance, 8), (ra, 2), (0, 1), (0, 2), (0, 1), (0, 10),
            (0, 2), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (sorted_channels, 1),
            (checksum is not None, 1), (0, 7)]
    if sorted_channels:
        tail += [(channel, (channels-1).bit_length()) for channel in order]
    asc += als + pack(tail) + bytes(8)  # no stored original file header/trailer
    if checksum is not None:
        asc += struct.pack(">I", checksum)
    return asc


def constant_packet(values, depth, random_access=False):
    data = b"".join(b"\0" if value == 0 else b"\x40" + value.to_bytes(depth//8, "big", signed=True)
                    for value in values)
    return (struct.pack(">I", len(data)+4) if random_access else b"") + data


def pcm(values, depth, order, count):
    bits = 16 if depth <= 16 else 32
    row = [values[order.index(i)] << (bits-depth) for i in range(len(order))]
    return b"".join(x.to_bytes(bits//8, sys.byteorder, signed=True) for x in row) * count


def checksum_bytes(values, depth, order, count, big):
    # libavcodec computes the 8-bit CRC over its signed 16-bit output lanes.
    # Its three-byte path extracts a native int32 after the endian conversion.
    out = pcm(values, depth, order, count)
    width = 2 if depth <= 16 else 4
    data = bytearray()
    for i in range(0, len(out), width):
        lane = out[i:i+width]
        encoded = lane if (sys.byteorder == "big") == big else lane[::-1]
        if depth == 24:
            encoded = encoded[1:] if sys.byteorder == "little" else encoded[:3]
        data.extend(encoded)
    return data


def open_cmd(extra, flags=0):
    return b"C" + struct.pack("<II", flags, len(extra)) + extra


def packet(data, pts):
    return b"P" + struct.pack("<II", pts, len(data)) + data


def verify(clients, events, label):
    results = [subprocess.run([c], input=events, capture_output=True, check=True) for c in clients]
    a, b = results
    logs = [re.sub(rb" @ 0x[0-9a-f]+", b"", result.stderr) for result in results]
    assert a.stdout == b.stdout, (label, a.stdout[:1024], b.stdout[:1024])
    assert logs[0] == logs[1], (label, logs)
    lines = a.stdout.decode().splitlines()
    frames = []
    for line in lines:
        if line.startswith("frame "):
            _, fmt, count, channels, hz, pts, data = line.split()
            frames.append((fmt, int(count), int(channels), int(hz), int(pts), bytes.fromhex(data)))
    return lines, frames, logs[0]


def expected(values, depth, order, count, pts):
    return ("s16" if depth <= 16 else "s32", count, len(order), RATE, pts, pcm(values,depth,order,count))


def precision(clients):
    rows = []
    for depth in (8, 16, 24, 32):
        hi = (1 << (depth-1))-1
        order = [2, 0, 1]
        blocks = [[-hi-1, hi, 0], [0, 1, -7], [hi, -hi, 37]]
        counts = [LENGTH, LENGTH, 5]
        frames = [packet(constant_packet(v,depth,random_access=i%2 == 0),i*LENGTH)
                  for i,v in enumerate(blocks)]
        wanted = [expected(v,depth,order,n,i*LENGTH) for i,(v,n) in enumerate(zip(blocks,counts))]
        for big in (False, True):
            crc = zlib.crc32(b"".join(checksum_bytes(v,depth,order,n,big) for v,n in zip(blocks,counts)))
            for name, flags, corrupt in (("valid", CRCCHECK|EXPLODE, False),
                                          ("ignore", 0, True), ("warn", CAREFUL, True),
                                          ("reject", CRCCHECK|EXPLODE, True)):
                extra = config(depth,order,sum(counts),big=big,distance=2,ra=1,checksum=crc ^ corrupt)
                lines, result, log = verify(clients,open_cmd(extra,flags)+b"".join(frames)+b"D",(depth,big,name))
                assert result == (wanted[:-1] if name == "reject" else wanted), (depth,big,name,lines,log)
                assert (b"CRC error" in log) == (name in ("warn","reject")), (depth,big,name,log)
                assert lines[0].startswith("open 0 ") and f"receive {EOF}" in lines
                if name == "reject":
                    assert f"send {INVALID}" in lines
                rows.append(dict(depth=depth,big=big,crc=name,decoded=len(result)))
    return rows


def lifetime(clients):
    depth, order = 16, [0, 1]
    extra = config(depth,order,37,distance=2,ra=1)
    vals = [[1444,-31],[7,99],[-16384,11]]
    a,b,c = [constant_packet(v,depth,i%2 == 0) for i,v in enumerate(vals)]
    script = open_cmd(extra) + packet(a,0) + b"R" + packet(b,16) + packet(c,32) + b"DF" + packet(a,100) + packet(b,116) + packet(c,132) + b"D"
    lines, actual, _ = verify(clients,script,"allocation failure and flush")
    assert f"send {-errno.ENOMEM}" in lines,lines
    assert actual == [expected(vals[i],depth,order,n,pts) for i,n,pts in
                      ((0,16,0),(2,5,32),(0,16,100),(1,16,116),(2,5,132))],lines
    # The native decoder ignores RA sizes in the config when that table is
    # supplied there. Such packets have no embedded size at either boundary.
    extra = config(depth,order,37,distance=2,ra=2) + struct.pack(">II",16,10)
    events = open_cmd(extra) + b"".join(packet(constant_packet(v,depth),16*i) for i,v in enumerate(vals))
    _, result, _ = verify(clients,events,"header RA sizes")
    assert result == [expected(v,depth,order,n,LENGTH*i) for i,(v,n) in enumerate(zip(vals,(16,16,5)))]
    return len(actual) + len(result)


def malformed(clients):
    for index, extra in enumerate((b"", config(16,[0],37)[:-1])):
        lines, frames, _ = verify(clients,open_cmd(extra),("bad extradata",index))
        assert lines == [f"open {INVALID}"] and not frames,lines
    for order in ([1,1], [3,1,2]):
        values = [19,-29,102][:len(order)]
        data = packet(constant_packet(values,16),0)
        lines, frames, log = verify(clients,open_cmd(config(16,order,LENGTH))+data,"invalid channel map")
        assert lines[0].startswith("open 0 ") and b"Invalid channel reordering" in log
        assert frames == [expected(values,16,list(range(len(order))),LENGTH,0)]
    return {"rejected": 2, "disabled_invalid_map": 2}


def client(build, work, name, cc):
    config = dict(line.split("=",1) for line in (build/"ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    exe = work/name
    providers = ["avcodec", "swresample", "avutil"]
    libs = [build/("lib"+lib)/("lib"+lib+".a") for lib in providers]
    for lib in providers:
        libs += shlex.split(config["EXTRALIBS-"+lib])
    subprocess.run([cc,"-std=c11","-O2","-I",build,"-I",(build/"src").resolve(),HERE/"packet_client.c",
                    *shlex.split(config.get("LDFLAGS","")),*libs,"-o",exe],check=True)
    return exe


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("stock","checked"):
        parser.add_argument("--"+key,type=Path,required=True)
    parser.add_argument("--cc",default="clang")
    parser.add_argument("--report",type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as t:
        clients = [client(getattr(args,n).resolve(),Path(t),n,args.cc) for n in ("stock","checked")]
        report = dict(precision=precision(clients),lifetime_frames=lifetime(clients),bad_configs=malformed(clients))
    if args.report:
        args.report.write_text(json.dumps(report,indent=2)+"\n")
    print(f"{len(report['precision'])} CRC/PCM configurations, {report['lifetime_frames']} lifecycle frames, "
          f"{report['bad_configs']} malformed configurations")
