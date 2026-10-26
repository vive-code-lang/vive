"""Write small sequential JPEGs from specified coefficients, without a JPEG library."""
import math
import struct


def segment(tag, body):
    return bytes((255, tag)) + struct.pack(">H", len(body) + 2) + body


def diagonals():
    positions = [(y, x) for y in range(8) for x in range(8)]
    return sorted(positions, key=lambda rc: (sum(rc), rc[1] if sum(rc) % 2 == 0 else rc[0]))


ZIGZAG = [8*y+x for y, x in diagonals()]
DC_SYMBOLS = list(range(12))
AC_SYMBOLS = [0, 240] + [16*r+s for r in range(16) for s in range(1, 11)]
BASIS = [[(1/math.sqrt(2) if k == 0 else 1) * math.cos((2*x + 1)*k*math.pi/16)
          for k in range(8)] for x in range(8)]


def huffman(table, symbols, length):
    counts = [0]*16
    counts[length-1] = len(symbols)
    return bytes([table, *counts, *symbols]), {
        symbol: format(i, f"0{length}b") for i, symbol in enumerate(symbols)}


def magnitude(value):
    n = abs(value).bit_length()
    return n, format(value if value >= 0 else value + (1 << n) - 1, f"0{n}b") if n else ""


DC, DC_CODES = huffman(0, DC_SYMBOLS, 4)
AC, AC_CODES = huffman(16, AC_SYMBOLS, 8)


def code_block(block, prev, dc_codes=DC_CODES, ac_codes=AC_CODES):
    size, bits = magnitude(block[0] - prev)
    out = [dc_codes[size], bits]
    zeros = 0
    for k in ZIGZAG[1:]:
        if not block[k]:
            zeros += 1
            continue
        while zeros >= 16:
            out.append(ac_codes[240])
            zeros -= 16
        size, bits = magnitude(block[k])
        out.extend((ac_codes[16*zeros + size], bits))
        zeros = 0
    if zeros:
        out.append(ac_codes[0])
    return "".join(out)


def flush(bits):
    bits += "1" * (-len(bits) % 8)
    return bytes(int(bits[i:i+8], 2) for i in range(0, len(bits), 8)).replace(b"\xff", b"\xff\0")


def spatial(block, quant, precision=8):
    # The cosine equation is independent of the checked Q15 integer transform.
    return [max(0, min((1 << precision)-1, math.floor((1 << (precision-1)) + 0.5 + sum(
        block[8*v+u] * quant[8*v+u] * BASIS[x][u] * BASIS[y][v]
        for v in range(8) for u in range(8)) / 4)))
        for y in range(8) for x in range(8)]


def coefficients(component, bx, by, seed, flat, precision=8):
    b = [0]*64
    b[0] = ((41*bx + 29*by + 17*component + 23*seed) % 113) - 56
    if precision == 12:
        b[0] = (-1 if (bx+by+component) % 2 == 0 else 1) * (12288 + (17*bx + 31*by) % 511)
    if flat:
        return b
    for j in (1, 2, 6, 22, 42, 63):
        v = (bx*13 + by*17 + component*7 + j*3 + seed*5) % 15 - 7
        b[ZIGZAG[j]] = v * (32 if precision == 12 and j != 6 else 1)
    if precision == 12:
        b[1] = (9000 + bx + by) * (1 if (component + bx) % 2 else -1)
    return b


def make(w, h, factors, scans=None, restart=0, seed=0, flat=False, sof=192, wide=False, precision=8):
    if scans is None:
        scans = [list(range(len(factors)))]
    mh, mv = [max(x) for x in zip(*factors)]
    dims = [(math.ceil(w*hf/mh), math.ceil(h*vf/mv)) for hf, vf in factors]
    n = len(factors)
    ids = list(range(1, n+1))
    quant = [[1 + (i*5 + t*7) % 9 for i in range(64)] for t in range(min(n, 2))]
    if precision == 12:
        for table in quant:
            table[0] = table[1] = 1
        dc, dc_codes = huffman(0, list(range(16)), 5)
        ac, ac_codes = huffman(16, [0,240]+[16*r+s for r in range(16) for s in range(1,15)], 8)
    else:
        dc, dc_codes, ac, ac_codes = DC, DC_CODES, AC, AC_CODES
    if wide:
        quant[0][ZIGZAG[6]] = 300
    qbody = b"".join(bytes((t + (16 if wide else 0),)) +
                     b"".join(vals[k].to_bytes(1+wide, "big") for k in ZIGZAG)
                     for t, vals in enumerate(quant))
    comps = b"".join(bytes((ids[i], 16*hf+vf, min(i, 1))) for i, (hf,vf) in enumerate(factors))
    packet = bytearray(b"\xff\xd8" + segment(224, b"JFIF\0\x01\x02\0\0\x01\0\x01\0\0") +
                       segment(219, qbody) + segment(sof, struct.pack(">BHHB", precision, h, w, n) + comps) +
                       segment(196, dc + ac))
    if restart:
        packet.extend(segment(221, struct.pack(">H", restart)))
    rendered = [[0]*(cw*ch) for cw,ch in dims]
    counts = {"restart": 0, "stuffed": 0, "blocks": 0}
    for order in scans:
        packet.extend(segment(218, bytes((len(order),)) + b"".join(bytes((ids[i], 0)) for i in order) +
                              b"\0\x3f\0"))
        single = len(order) == 1
        nx = math.ceil(dims[order[0]][0]/8) if single else math.ceil(w/(8*mh))
        ny = math.ceil(dims[order[0]][1]/8) if single else math.ceil(h/(8*mv))
        prev = [0]*n
        bits = ""
        for m in range(nx*ny):
            if restart and m and m % restart == 0:
                entropy = flush(bits)
                counts["stuffed"] += entropy.count(b"\xff\0")
                packet.extend(entropy + bytes((255, 208+(m//restart-1)%8)))
                counts["restart"] += 1
                bits = ""
                prev = [0]*n
            for i in order:
                hf, vf = (1,1) if single else factors[i]
                cw,ch = dims[i]
                for j in range(vf):
                    for k in range(hf):
                        bx,by = (m%nx)*hf+k, (m//nx)*vf+j
                        block = coefficients(i, bx, by, seed, flat, precision)
                        bits += code_block(block, prev[i], dc_codes, ac_codes)
                        counts["blocks"] += 1
                        prev[i] = block[0]
                        pixels = spatial(block, quant[min(i, 1)], precision)
                        for y in range(min(8, ch-by*8)):
                            length = max(0, min(8, cw-bx*8))
                            at = (by*8+y)*cw + bx*8
                            rendered[i][at:at+length] = pixels[8*y:8*y+length]
        entropy = flush(bits)
        counts["stuffed"] += entropy.count(b"\xff\0")
        packet.extend(entropy)
    packet.extend(b"\xff\xd9")
    raw = (b"".join(bytes(plane) for plane in rendered) if precision == 8 else
           b"".join((v << 4).to_bytes(2, "little") for plane in rendered for v in plane))
    return bytes(packet), raw, counts
