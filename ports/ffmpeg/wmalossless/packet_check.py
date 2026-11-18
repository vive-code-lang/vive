"""Author raw WMA tiles and split successive frames across packet boundaries."""
from pathlib import Path
import struct
import subprocess


def put(value,width):
    return format(value & ((1 << width) - 1), f"0{width}b") if width else ""


def octets(bits):
    bits += "0" * (-len(bits) % 8)
    return bytes(int(bits[i:i+8],2) for i in range(0,len(bits),8))


def zero_predictor_frame(depth, channels, count):
    # Transmit one AC tap, a two-tap cross-channel predictor, one adaptive
    # stage per channel and a V3 LPC header. Zero coefficients and residuals
    # reconstruct silence independently of the filter implementation.
    fields = "10" + "1" + "0111"  # aligned, no skips, seekable, AC, stereo and MCLMS
    fields += put(0,4) + put(0,4)  # one AC tap with coefficient 1
    fields += put(0,4) + put(1,4) + "1" + put(0,1)
    fields += "00" * (2 * channels * channels + channels * (channels-1) // 2)
    fields += "1"
    for ch in range(channels):
        fields += "000" + put(0,7) + put(1,4) + put(0,3) + "0" + "00"
    fields += "000" + put(2,8)
    fields += "0" + "1" * channels + "1"  # compressed, coded channels, LPC
    fields += put(0,5) + put(1,4) + put(0,3) + "00" * channels
    fields += "0"  # no padding
    for ch in range(channels):
        fields += "0" + put(0,depth) + put(0,depth+1) + "0" * (count-1)
    return fields, bytes(count * channels * (2 if depth == 16 else 4))


def unequal_frame(depth, frame):
    # Channel 0 uses 64+64 samples. Channel 1 uses 32+32+64. Every raw
    # tile carries both residual planes but emits only participating channels.
    fields = "0" + "10" + "01" + "00" + "00" + "11" + "01" + "0"
    planes = [bytearray(),bytearray()]
    for tile,(count,active) in enumerate(((64,1),(32,2),(32,2),(64,3))):
        fields += "011" + put(depth-2,5)
        for ch in range(2):
            for i in range(count):
                value = (i+ch+tile+frame)%4-2
                fields += put(value,2)
                if active & (1<<ch):
                    planes[ch] += (value << (14 if depth == 16 else 30)).to_bytes(2 if depth==16 else 4,"little",signed=True)
    return fields,b"".join(planes)


def fixture(path, depth, channels, align, prefix, kind="raw"):
    width = align.bit_length() + 3
    n, frames = 128, 6
    encoded, decoded = [], bytearray()
    for frame in range(frames):
        payload = "10"  # aligned tiling and no initial or final skip
        payload += "0"  # inherited filter state, sufficient for a raw tile
        payload += "11" + put(depth-2,5)
        pcm = bytearray()
        for ch in range(channels):
            for i in range(n):
                value = (i * 3 + ch + frame) % 4 - 2
                payload += put(value,2)
                scaled = value << (14 if depth == 16 else 30)
                pcm += scaled.to_bytes(2 if depth == 16 else 4,"little",signed=True)
        if kind == "filters":
            payload,pcm = zero_predictor_frame(depth,channels,n)
        if kind == "unequal":
            payload,pcm = unequal_frame(depth,frame)
        decoded += pcm
        if prefix:
            length = width + len(payload) + 2
            payload = put(length,width) + payload + "0"
        encoded.append(payload+"0")
    flags = 6 | (0x40 if prefix else 0) | (0x100 if kind=="filters" else 0) | (0x10 if kind=="unequal" else 0)
    wire = bytearray(struct.pack("<BBHII",depth,channels,flags,8000,align))
    capacity = align*8 - 6 - width
    at = 0
    bits = "".join(encoded)
    boundaries, total = [0], 0
    for frame in encoded:
        total += len(frame)
        boundaries.append(total)
    while at < total:
        seq = at//capacity
        previous = 0 if at in boundaries else min(capacity,next(x for x in boundaries if x>at)-at)
        hdr = put(seq,4)+"00"+put(previous,width)
        body = bits[at:at+capacity]
        frame = octets(hdr+body)
        wire += struct.pack("<I",len(frame))+frame
        at += capacity
    path.write_bytes(wire)
    return bytes(decoded)


def check(programs,out):
    results=[]
    for prefix in (False,True):
        for depth,channels,align,kind in ((16,1,45,"raw"),(24,2,73,"raw"),(16,6,240,"raw"),
                (16,2,90,"filters"),(24,2,97,"filters"),(16,2,119,"unequal")):
            path=out/f"{kind}-{depth}-{channels}-{prefix}.packets"
            expected=fixture(path,depth,channels,align,prefix,kind)
            ref,got=[subprocess.run([p,path,"8"],capture_output=True,check=True).stdout for p in programs]
            assert ref == got, (kind,prefix,depth,channels,len(ref),len(got))
            assert ref == expected, (kind,prefix,depth,channels,len(expected),len(ref),
                  next((i for i,(a,b) in enumerate(zip(expected,ref)) if a!=b),None))
            results.append((kind,prefix,depth,channels,len(ref),len(expected)))
    return results
