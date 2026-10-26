"""Cross-check Adobe color and upsampling using the same entropy under neutral IDs."""
import struct

from jpeg_fixtures import make, segment
from progressive_fixtures import make_progressive

GO = "6885bad7dd86880be6929c02085e5c7a67ff2887"
EXTERNAL = {name:f"https://raw.githubusercontent.com/golang/go/{GO}/src/image/testdata/{name}"
            for name in ("video-001.cmyk.jpeg","video-001.rgb.jpeg")}
FORMATS = {1:"yuvj444p",2:"yuvj422p",3:"yuvj420p",12:"gbrp",13:"gbrp16le",14:"gbrap",15:"yuva444p"}


def relabel(packet, labels, transform):
    out = bytearray(packet[:2])
    if transform is not None:
        out.extend(segment(238,b"Adobe\x00\x64\0\0\0\0"+bytes([transform])))
    at, mapping = 2, {}
    while at < len(packet):
        assert packet[at] == 255
        tag = packet[at+1]
        if tag == 217:
            out.extend(packet[at:])
            break
        end = at+2+int.from_bytes(packet[at+2:at+4],"big")
        data = bytearray(packet[at+4:end])
        if tag in (192,193,194,195):
            assert data[5] == len(labels)
            for i,label in enumerate(labels):
                pos = 6+3*i
                mapping[data[pos]],data[pos] = label,label
        if tag == 218:
            for i in range(data[0]):
                pos = 1+2*i
                data[pos] = mapping[data[pos]]
        if tag != 238 or data[:5] != b"Adobe":
            out.extend(segment(tag,data))
        at = end
        if tag == 218:
            while True:
                mark = packet.index(b"\xff",at)
                out.extend(packet[at:mark])
                if packet[mark+1] != 0 and not 208 <= packet[mark+1] <= 215:
                    at = mark
                    break
                out.extend(packet[mark:mark+2])
                at = mark+2
    return bytes(out)


def widen(plane, w,h,cw,ch):
    if (cw,ch) == (w,h):
        return plane
    full = []
    for y in range(h):
        y0,y1 = (y,y) if ch == h else (y//2,min((y+1)//2,ch-1))
        for x in range(w):
            x0,x1 = (x,x) if cw == w else (x//2,min((x+1)//2,cw-1))
            top = (plane[cw*y0+x0]+plane[cw*y0+x1])//2
            bottom = (plane[cw*y1+x0]+plane[cw*y1+x1])//2
            full.append((top+bottom)//2)
    return bytes(full)


def independent(stock,neutral,layout,w,h):
    # Stock decodes only the neutral image's coded components. Channel order,
    # chroma reconstruction and multiplication then run independently in Python.
    stock.image.write_bytes(neutral)
    source_fmt = stock.probe()["pix_fmt"]
    control = stock.decode(neutral,source_fmt)
    assert not control.returncode
    data = control.stdout
    if layout <= 3 or layout == 13:
        assert len(data) > 0
        return data,source_fmt
    n = w*h
    if layout == 12:
        cw,ch = {"yuvj444p":(w,h),"yuvj422p":((w+1)//2,h),"yuvj440p":(w,(h+1)//2)}[source_fmt]
        cn = cw*ch
        green = widen(data[n:n+cn],w,h,cw,ch)
        blue = widen(data[n+cn:],w,h,cw,ch)
        return green+blue+data[:n],source_fmt
    cw,ch = {"yuva444p":(w,h),"yuva420p":((w+1)//2,(h+1)//2)}[source_fmt]
    cn = cw*ch
    first = data[:n]
    second = widen(data[n:n+cn],w,h,cw,ch)
    third = widen(data[n+cn:n+2*cn],w,h,cw,ch)
    black = data[n+2*cn:]
    assert len(black) == n
    if layout == 14:
        out = [bytes(c*k*257//65536 for c,k in zip(plane,black)) for plane in (second,third,first)]
    else:
        out = [bytes((255-y)*k*257//65536 for y,k in zip(first,black))]
        out += [bytes(128+(128-c)*k*257//65536 for c,k in zip(plane,black)) for plane in (second,third)]
    return b"".join(out)+bytes([255])*n,source_fmt


def cases(c,stock,cli,historical,samples):
    candidates=[]
    def add(name, labels, trans, factors, progressive=False, precision=8, scans=None):
        if progressive:
            packet,_,counts = make_progressive(19,23,factors,precision=precision,restart=2)
        else:
            packet,_,counts = make(19,23,factors,scans=scans,precision=precision,restart=2,
                                    sof=193 if precision==12 else 192)
        candidates.append((name,relabel(packet,labels,trans),len(factors),counts))
    full3,full4,sub = [(1,1)]*3, [(1,1)]*4, [(2,2),(1,1),(1,1)]
    add("adobe-numeric-rgb",b"\1\2\3",0,full3,scans=[[2],[0],[1]])
    add("named-rgb-no-app14",b"RGB",None,full3)
    add("adobe-rgb-progressive",b"RGB",0,full3,True)
    add("adobe-rgb12",b"RGB",0,full3,precision=12)
    add("named-rgb-440",b"RGB",None,[(1,2),(1,1),(1,1)])
    add("named-rgb-422",b"RGB",None,[(2,1),(1,1),(1,1)])
    add("adobe-rgb-420",b"RGB",0,sub)
    add("adobe-cmyk",b"CMYK",0,full4)
    add("named-cmyk-no-app14",b"CMYK",None,full4,scans=[[3],[1,2],[0]])
    add("adobe-cmyk-progressive",b"CMYK",0,full4,True)
    add("adobe-ycck",b"\1\2\3\4",2,full4)
    add("adobe-ycck-progressive",b"\1\2\3\4",2,full4,True)
    add("adobe-cmyk-420-full-k",b"CMYK",0,sub+[(2,2)])
    add("adobe-cmyk-420-small-k",b"CMYK",0,sub+[(1,1)])
    add("adobe-ycck-420",b"\1\2\3\4",2,sub+[(2,2)],True)
    if samples:
        for name,url in EXTERNAL.items():
            candidates.append((name,(samples/name).read_bytes(),4 if "cmyk" in name else 3,{"source":url}))
    rows=[]
    for name,packet,n,details in candidates:
        w,h,layout,size = c.metadata(packet)
        fmt = FORMATS[layout]
        checked,used = c.pixels(packet+b"\xff\xd8",size)
        assert used == len(packet)
        portable,scalar_used = c.pixels(packet,size,method=2)
        assert scalar_used == used
        c.pixels(packet,size-1,valid=False)
        oracle,neutral = independent(stock,relabel(packet,bytes(range(1,n+1)),None),layout,w,h)
        assert checked == oracle,name
        direct = stock.decode(packet,fmt)
        assert direct.returncode==0 and direct.stdout==checked,name
        probe=stock.probe()
        assert (probe["width"],probe["height"],probe["pix_fmt"]) == (w,h,fmt)
        scalar = stock.decode(packet,fmt,"simple")
        assert scalar.returncode==0 and scalar.stdout==portable,name
        precision = 12 if layout==13 else 8
        count=size//(2 if precision==12 else 1)
        record={"name":name,"process":"DCT color","stock_stream":probe,"raw_bytes":size,
                "sample_precision":precision,"bytes_consumed":used,"detail":details,
                "neutral_component_format":neutral,"independent_pixel_samples":count,
                "stock_pixels":{"samples":count,"different":0,"max_abs":0,"sum_abs":0}}
        if cli:
            record["cli"]=cli.frames(packet,fmt,checked)
        if historical:
            record["historical_cli"]=historical.frames(packet,fmt,checked,valid=False)
        rows.append(record)
    return rows


def refusals():
    packet,_,_=make(12,9,[(1,1)]*4)
    invalid = relabel(packet,b"CMYK",0)
    sof=invalid.index(b"\xff\xc0")
    sos=invalid.index(b"\xff\xda")
    high,_,_=make(12,9,[(2,2),(1,1),(1,1),(1,1)],precision=12,sof=193)
    pg,_,_=make_progressive(16,9,[(1,1)]*4)
    pg=relabel(pg,b"CMYK",0)
    later=pg.index(b"\xff\xda",pg.index(b"\xff\xda")+2)
    return {
        "adobe-repeated-frame-id":(invalid[:sof+13]+b"C"+invalid[sof+14:],False),
        "adobe-undefined-scan-id":(invalid[:sos+7]+b"X"+invalid[sos+8:],False),
        "adobe-ten-plus-samples-per-mcu":(invalid[:sof+11]+b"\x44"+invalid[sof+12:],False),
        "unsupported-high-depth-subsampled-fourth-plane":(relabel(high,b"CMYK",0),False),
        "adobe-conflicting-transform-between-scans":(
            pg[:later]+segment(238,b"Adobe\x00\x64\0\0\0\0\2")+pg[later:],True),
    }
