"""Encode known samples with the T.81 Annex H lossless Huffman process."""
import math
import struct

from jpeg_fixtures import flush, huffman, magnitude, segment


def prediction(method, left, above, corner):
    if method == 1:
        return left
    if method == 2:
        return above
    if method == 3:
        return corner
    if method == 4:
        return left + above - corner
    if method == 5:
        return left + (above-corner)//2
    if method == 6:
        return above + (left-corner)//2
    return (left+above)//2


def lossless(w, h, factors, predictor=1, precision=8, pt=0, restart_rows=0, order=None, values=None):
    n = len(factors)
    packed = n > 1 and all(pair == (1,1) for pair in factors)
    mh, mv = (max(v) for v in zip(*factors))
    dims = [(math.ceil(w*hf/mh), math.ceil(h*vf/mv)) for hf,vf in factors]
    code_max = (1 << (precision-pt)) - 1
    if packed:
        limit = 256 if precision == 9 else 1 << precision
        pixels = [[((x*(27+i*3) + y*(41-i*7) + 11*x*y + 67*i) *
                    (1 if limit <= 256 else 17) + i*101) % limit for i in range(n)]
                  for y in range(h) for x in range(w)]
        planes = [[] for _ in factors]
        raw = bytearray()
        for pix in pixels:
            b,g,r = pix[:3]
            codes = ([(b+2*g+r)//4, b-g+256, r-g+256] if precision == 9 else [r,g,b])
            if n == 4:
                codes.append(pix[3])
            for plane,value in zip(planes,codes):
                plane.append(value >> pt)
            decoded = [(value >> pt) << pt for value in codes]
            if precision == 9:
                ycode,db,dr = decoded[:3]
                g = ycode - (db+dr-512)//4
                b, r = (db+g) % 256, (dr+g) % 256
            else:
                r,g,b = decoded[:3]
            if precision <= 9:
                if n == 4:
                    raw.append(decoded[3])
                raw.extend((b,g%256,r))
            else:
                channels = [r,g,b,decoded[3]] if n == 4 else [b,g,r]
                raw.extend(b"".join(v.to_bytes(2,"little") for v in channels))
    else:
        planes = []
        for i,(cw,ch) in enumerate(dims):
            if values is None:
                plane = [((x*73 + y*121 + x*y*33 + i*67 + (x ^ (3*y))*119) *
                          (13 if precision > 8 else 1) + 37) & code_max for y in range(ch) for x in range(cw)]
            else:
                plane = values[i]
            planes.append(plane)
        storage_bits = 16 if precision > 8 else 8
        raw = bytearray()
        for plane in planes:
            for sample in plane:
                raw.extend((sample << (pt+storage_bits-precision)).to_bytes(storage_bits//8, "little"))
    identifiers = list(range(1,n+1))
    table, codes = huffman(0, list(range(17)), 5)
    comps = b"".join(bytes((identifiers[i],16*hf+vf,0)) for i,(hf,vf) in enumerate(factors))
    packet = bytearray(b"\xff\xd8" + segment(195,struct.pack(">BHHB",precision,h,w,n)+comps) + segment(196,table))
    stats = {"predictor": predictor, "point_transform": pt, "coded_precision": precision,
             "scans": 0, "restarts": 0, "stuffed": 0, "category_16": 0, "samples": 0}
    for scan in order if order is not None else [list(range(n))]:
        single = len(scan) == 1
        nx,ny = dims[scan[0]] if single else (math.ceil(w/mh),math.ceil(h/mv))
        ri = restart_rows*nx
        if ri:
            packet.extend(segment(221,struct.pack(">H",ri)))
        packet.extend(segment(218,bytes([len(scan)]) + b"".join(bytes([identifiers[i],0]) for i in scan)
                              + bytes((predictor,0,pt))))
        stats["scans"] += 1
        bits = []
        def finish():
            block = flush("".join(bits))
            stats["stuffed"] += block.count(b"\xff\0")
            packet.extend(block)
            bits.clear()
        for my in range(ny):
            if my and ri and my % restart_rows == 0:
                finish()
                packet.extend(bytes((255, 208+((my//restart_rows - 1) % 8))))
                stats["restarts"] += 1
            for mx in range(nx):
                for i in scan:
                    cw,ch = dims[i]
                    hf,vf = (1,1) if single else factors[i]
                    def sample(x,y):
                        return planes[i][min(y,ch-1)*cw + min(x,cw-1)]
                    for j in range(vf):
                        for k in range(hf):
                            x, y = mx*hf+k, my*vf+j
                            top = j == 0 and (my == 0 or (ri and my % restart_rows == 0))
                            if top:
                                pred = sample(x-1,y) if x else (code_max+1)//2
                            elif not x:
                                pred = sample(x,y-1)
                            else:
                                pred = prediction(predictor,sample(x-1,y),sample(x,y-1),sample(x-1,y-1))
                            diff = (sample(x,y)-pred + 32768) % 65536 - 32768
                            category, extra = magnitude(diff)
                            if category == 16:
                                stats["category_16"] += 1
                                extra = ""
                            stats["samples"] += 1
                            bits.extend((codes[category],extra))
        finish()
    packet.extend(b"\xff\xd9")
    return bytes(packet), bytes(raw), stats
