"""Independent SOF2 spectral-selection and successive-approximation writer."""
import math
import struct

from jpeg_fixtures import AC_SYMBOLS, DC, DC_CODES, ZIGZAG, coefficients, flush, huffman, magnitude, make, segment, spatial

PROG_AC, CODES = huffman(16, AC_SYMBOLS + list(range(16, 240, 16)), 8)


def ac_events(block, ss, se, ah, al, codes):
    bands = [block[ZIGZAG[k]] for k in range(ss, se + 1)]
    new = [j for j,v in enumerate(bands) if (abs(v) >> al) and (not ah or abs(v) >> al == 1)]
    last = new[-1] if new else -1
    head, correction, zeros = "", "", 0
    for j in range(last + 1):
        v = bands[j]
        if ah and abs(v) >> ah:
            correction += str((abs(v) >> al) & 1)
        elif not abs(v) >> al:
            zeros += 1
            if zeros == 16:
                head += codes[240] + correction
                correction, zeros = "", 0
        else:
            scaled = (abs(v) >> al) * (1 if v > 0 else -1)
            n, bits = magnitude(scaled)
            head += codes[16*zeros+n] + bits + correction
            correction, zeros = "", 0
    if last == len(bands)-1:
        return head, None
    tail = "".join(str((abs(v) >> al) & 1) for v in bands[last+1:] if ah and abs(v) >> ah)
    return head, tail


def encode_ac_interval(blocks, ss, se, ah, al, counts, codes):
    out, tails = [], []

    def send_run():
        if tails:
            n = len(tails)
            shift = n.bit_length()-1
            extra = format(n-(1 << shift), f"0{shift}b") if shift else ""
            out.extend((codes[shift*16], extra, "".join(tails)))
            counts["longest_eobrun"] = max(counts["longest_eobrun"], n)
            tails.clear()

    for _,block in blocks:
        head, tail = ac_events(block, ss, se, ah, al, codes)
        if head:
            send_run()
            out.append(head)
        if tail is not None:
            tails.append(tail)
    send_run()
    return "".join(out)


def make_progressive(w, h, factors, restart=0, stop=None, dc_only=False, seed=0, precision=8):
    base,_,_ = make(w,h,factors,restart=restart, precision=precision)
    header = base[:base.index(b"\xff\xda")].replace(b"\xff\xc0", b"\xff\xc2", 1)
    dht = header.index(b"\xff\xc4")
    dht_end = dht + 2 + int.from_bytes(header[dht+2:dht+4], "big")
    if precision == 12:
        dc, dc_codes = huffman(0, list(range(16)), 5)
        ac, codes = huffman(16, [0,240]+[16*r+s for r in range(16) for s in range(1,15)]+
                            list(range(16,240,16)), 8)
    else:
        dc,dc_codes,ac,codes = DC,DC_CODES,PROG_AC,CODES
    out = bytearray(header[:dht] + segment(196, dc + ac) + header[dht_end:])
    n = len(factors)
    mh, mv = [max(x) for x in zip(*factors)]
    dims = [(math.ceil(w*hf/mh), math.ceil(h*vf/mv)) for hf,vf in factors]
    all_components = list(range(n))
    scans = [(all_components,0,0,0,2)]
    for i in all_components:
        scans.extend([([i],1,5,0,2), ([i],6,63,0,2)])
    for al in [1,0]:
        scans.append((all_components,0,0,al+1,al))
        scans.extend(([i],1,63,al+1,al) for i in all_components)
    if dc_only:
        scans = [(all_components,0,0,0,0)]
    if stop is not None:
        scans = scans[:stop]
    transmitted = [[None]*64 for _ in factors]
    counts = {"restart": 0, "stuffed": 0, "scans":len(scans), "longest_eobrun":0,
              "new_ac_scans":0, "ac_refinement_scans":0, "dc_refinement_scans":0}

    def block(i,bx,by):
        b = coefficients(i,bx,by,seed,False,precision)
        # Quiet runs span multiple blocks and have refinement bits for older
        # nonzeros, exercising both EOBRUN and ZRL before a new AC sample.
        if (bx + by + i) % 5 < 3:
            for k in range(6,64):
                b[ZIGZAG[k]] = 0
        return b

    for order,ss,se,ah,al in scans:
        for i in order:
            for k in range(ss,se+1):
                transmitted[i][k] = al
        counts["new_ac_scans"] += bool(ss and not ah)
        counts["ac_refinement_scans"] += bool(ss and ah)
        counts["dc_refinement_scans"] += bool(not ss and ah)
        selectors = b"".join(bytes((i+1,0)) for i in order)
        out.extend(segment(218, bytes((len(order),))+selectors+bytes((ss,se,16*ah+al))))
        single = len(order)==1
        nx = math.ceil(dims[order[0]][0]/8) if single else math.ceil(w/(8*mh))
        ny = math.ceil(dims[order[0]][1]/8) if single else math.ceil(h/(8*mv))
        interval = restart or nx*ny
        for start in range(0,nx*ny,interval):
            blocks = []
            for m in range(start,min(start+interval,nx*ny)):
                for i in order:
                    hf,vf = (1,1) if single else factors[i]
                    for j in range(vf):
                        for k in range(hf):
                            blocks.append((i,block(i, (m%nx)*hf+k, (m//nx)*vf+j)))
            if ss:
                bits = encode_ac_interval(blocks,ss,se,ah,al,counts,codes)
            elif ah:
                bits = "".join(str((b[0] >> al) & 1) for _,b in blocks)
            else:
                prev = [0]*n
                fields = []
                for i,b in blocks:
                    val = b[0] >> al
                    size,value = magnitude(val-prev[i])
                    fields.extend((dc_codes[size],value))
                    prev[i] = val
                bits = "".join(fields)
            if start:
                out.extend(bytes((255, 208+(start//interval-1)%8)))
                counts["restart"] += 1
            data = flush(bits)
            counts["stuffed"] += data.count(b"\xff\0")
            out.extend(data)
    out.extend(b"\xff\xd9")
    planes = []
    for i,(cw,ch) in enumerate(dims):
        plane = [0]*(cw*ch)
        quant = [1+(k*5 + min(i,1)*7)%9 for k in range(64)]
        if precision == 12:
            quant[0] = quant[1] = 1
        for by in range((ch+7)//8):
            for bx in range((cw+7)//8):
                vals = block(i,bx,by)
                for k,natural in enumerate(ZIGZAG):
                    value = vals[natural]
                    al = transmitted[i][k]
                    vals[natural] = (0 if al is None else ((value >> al) << al) if k == 0 else
                                     ((abs(value) >> al) << al) * (1 if value >= 0 else -1))
                pixels = spatial(vals, quant, precision)
                for y in range(min(8,ch-8*by)):
                    length = min(8,cw-8*bx)
                    at = (8*by+y)*cw + 8*bx
                    plane[at:at+length] = pixels[8*y:8*y+length]
        planes.append(plane)
    raw = (b"".join(bytes(p) for p in planes) if precision == 8 else
           b"".join((v << 4).to_bytes(2, "little") for p in planes for v in p))
    return bytes(out), raw, counts
