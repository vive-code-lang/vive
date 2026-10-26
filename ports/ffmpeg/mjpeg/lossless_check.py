"""Compare SOF3 samples, including point transforms and reversible packed color."""
import struct
import subprocess
import tempfile

from lossless_fixtures import lossless


FORMATS = ("gray", "yuvj444p", "yuvj422p", "yuvj420p", "gray16le", "yuv444p16le",
           "yuv422p16le", "yuv420p16le", "bgr24", "abgr", "bgr48le", "rgba64le")
PYDICOM = {name: "https://raw.githubusercontent.com/pydicom/pydicom-data/abc42b90985fb6cf385aa4af766d2c9c94a257a4/data_store/data/"+name
           for name in ("JPEG-LL.dcm","JPGLosslessP14SV1_1s_1f_8b.dcm")}


def metric(actual, reference, precision, layout):
    assert len(actual) == len(reference) > 0
    if layout in (4,5,6,7,10,11):
        actual = [v for v, in struct.iter_unpack("<H", actual)]
        reference = [v for v, in struct.iter_unpack("<H", reference)]
    shift = (8 if layout < 4 else 16) - precision if layout < 8 else 0
    delta = [abs((v >> shift) - (r >> shift)) for v,r in zip(actual,reference)]
    return {"samples":len(delta), "different":sum(v != 0 for v in delta),
            "max_abs":max(delta), "sum_abs":sum(delta)}


def djpeg_gray(djpeg, packet, width, height, precision):
    # djpeg may fill stdout while it is still reading a large compressed
    # fragment. A seekable input avoids bidirectional pipe backpressure.
    with tempfile.TemporaryFile() as source:
        source.write(packet)
        source.seek(0)
        ref = subprocess.run([djpeg,"-pnm"],stdin=source,capture_output=True,check=True,timeout=30)
    magic,shape,maximum,pixels = ref.stdout.split(b"\n",3)
    assert not ref.stderr and magic == b"P5" and tuple(map(int,shape.split())) == (width,height)
    assert int(maximum) == (1 << precision)-1
    if precision > 8:
        be = pixels
        pixels = bytearray(be)
        pixels[::2],pixels[1::2] = be[1::2],be[::2]
    return bytes(pixels)


def first_dc_category(packet):
    # The two external grayscale files each select their first explicit DC table.
    start = packet.index(b"\xff\xc4")+4
    counts = packet[start+1:start+17]
    values = packet[start+17:start+17+sum(counts)]
    sos = packet.index(b"\xff\xda")
    at = sos+2+int.from_bytes(packet[sos+2:sos+4],"big")
    bits = int.from_bytes(packet[at:at+4].replace(b"\xff\0",b"\xff")[:2],"big")
    first = symbols = 0
    for width,count in enumerate(counts,1):
        code = bits >> (16-width)
        if first <= code < first+count:
            return values[symbols+code-first]
        first = (first+count)*2
        symbols += count
    raise ValueError("missing first lossless Huffman symbol")


def verify(c, stock, cli, historical, name, packet, ideal, detail, divergence=None):
    w,h,layout,size = c.metadata(packet)
    precision = packet[packet.index(b"\xff\xc3")+4]
    image, used = c.pixels(packet+b"\xff\xd8", size)
    assert used == len(packet)
    for method in (1,2):
        assert c.pixels(packet,size,method=method) == (image,used)
    c.pixels(packet,size-1,valid=False)
    if ideal is not None:
        assert image == ideal, name
    ref = stock.decode(packet,FORMATS[layout])
    portable = stock.decode(packet,FORMATS[layout],"simple")
    assert ref.returncode == portable.returncode == 0, (name,ref.stderr)
    probe = stock.probe()
    assert (probe["width"], probe["height"], probe["pix_fmt"]) == (w,h,FORMATS[layout])
    difference = metric(image,ref.stdout,precision,layout)
    assert (difference["different"] != 0) == bool(divergence), (name,difference)
    if not divergence:
        assert ref.stdout == portable.stdout
    record = {"name":name, "process":"SOF3 lossless Huffman", "sample_precision":precision,
              "bytes_consumed":used, "raw_bytes":size, "stock_stream":probe, "entropy":detail,
              "stock_pixels":difference, "independent_samples":ideal is not None}
    if divergence:
        record.update({"reason":divergence,"stock_simple_pixels":metric(image,portable.stdout,precision,layout),
                       "stock_decode_messages":[line.split("] ",1)[-1] for line in ref.stderr.decode().splitlines()]})
        if size <= 16:
            record.update({"expected_hex":ideal.hex(),"stock_hex":ref.stdout.hex()})
    if cli:
        record["cli"] = cli.frames(packet,FORMATS[layout],image)
    if historical:
        record["historical_cli"] = historical.frames(packet,FORMATS[layout],image,valid=False)
    return record


def lossless_cases(c,stock,cli,historical,samples,djpeg):
    rows,standards = [],[]
    gray = [(1,1)]
    sf422, sf420 = [(2,1),(1,1),(1,1)], [(2,2),(1,1),(1,1)]
    def independent(name, factors, **options):
        packet,ideal,detail = lossless(19,23,factors,**options)
        assert not detail["category_16"]
        rows.append(verify(c,stock,cli,historical,name,packet,ideal,detail))
    for method in range(1,8):
        independent(f"lossless-gray-predictor-{method}",gray,predictor=method,restart_rows=1)
    for precision,pt in ((2,0),(4,1),(8,3),(10,1),(12,0),(16,0)):
        independent(f"lossless-gray-{precision}-pt{pt}",gray,
                    precision=precision,pt=pt,predictor=6,restart_rows=3)
    for name,factors,order,p,pt in (
            ("lossless-planar-444-split",[(1,2)]*3,[[2],[0],[1]],8,0),
            ("lossless-planar-422",sf422,None,12,2),("lossless-planar-420",sf420,None,8,0),
            ("lossless-bgr",[(1,1)]*3,None,8,0),("lossless-abgr",[(1,1)]*4,None,8,1),
            ("lossless-9bit-rct",[(1,1)]*3,None,9,0),("lossless-9bit-rct-alpha",[(1,1)]*4,None,9,1),
            ("lossless-bgr48",[(1,1)]*3,None,10,1),("lossless-rgba64",[(1,1)]*4,None,12,0),
            ("lossless-bgr48-16",[(1,1)]*3,None,16,1)):
        independent(name,factors,order=order,precision=p,pt=pt,predictor=5,restart_rows=2)
    # FFmpeg's actual lossless encoder emits subsampled YCbCr, 9-bit reversible
    # color for BGR(A), and its own Huffman tables. Original input bytes are the oracle.
    w,h = 37,31
    for fmt,n in (("yuvj444p",3*w*h),("yuvj422p",w*h+2*((w+1)//2)*h),
                  ("yuvj420p",w*h+2*((w+1)//2)*((h+1)//2)),("bgr24",3*w*h),("bgra",4*w*h)):
        raw = bytes((i*73+(i//19)*13+(i*i//17)) % 256 for i in range(n))
        if fmt == "bgra":
            ideal = bytes(raw[j] for i in range(0,n,4) for j in (i+3,i,i+1,i+2))
        else:
            ideal = raw
        for pred in (1,2,3):
            packet = subprocess.check_output([stock.ffmpeg,"-v","error","-f","rawvideo","-pixel_format",fmt,
                "-video_size",f"{w}x{h}","-i","pipe:0","-frames:v","1","-c:v","ljpeg","-pred",str(pred),
                "-threads","1","-f","image2pipe","pipe:1"], input=raw)
            rows.append(verify(c,stock,cli,historical,f"stock-ljpeg-{fmt}-pred{pred}",packet,ideal,
                               {"stock_encoder":"ljpeg","encoder_pred":pred,"input_format":fmt}))
    if samples:
        for name,url in PYDICOM.items():
            dicom = (samples/name).read_bytes()
            # Both pinned DICOM files contain one frame. Reassemble their
            # length-delimited fragments before presenting the JPEG to either codec.
            pos = dicom.index(b"\xff\xd8") - 8
            fragments = []
            while dicom[pos:pos+4] == b"\xfe\xff\x00\xe0":
                size = int.from_bytes(dicom[pos+4:pos+8],"little")
                fragments.append(dicom[pos+8:pos+8+size])
                pos += 8+size
            assert dicom[pos:pos+8] == b"\xfe\xff\xdd\xe0\0\0\0\0"
            payload = b"".join(fragments)
            end = payload.rindex(b"\xff\xd9")+2
            assert payload[end:] in (b"", b"\0", b"\xff")
            packet = payload[:end]
            w,h,layout,_ = c.metadata(packet)
            precision = packet[packet.index(b"\xff\xc3")+4]
            reason = None
            if name == "JPEG-LL.dcm":
                if not djpeg:
                    continue
                reason = "This 16-bit image begins with implicit category 16; stock later reports entropy exhaustion."
            reference = djpeg_gray(djpeg, packet, w,h,precision) if djpeg else None
            detail = {"source":url,"fragment_bytes":list(map(len,fragments)),"container_bytes":len(dicom),
                      "item_padding_hex":payload[end:].hex(),"first_dc_category":first_dc_category(packet),
                      "djpeg_reference":bool(djpeg)}
            record = verify(c,stock,cli,historical,"pydicom-"+name,packet,reference,detail,reason)
            (standards if reason else rows).append(record)
    half,expected,stats = lossless(1,1,gray,precision=16,values=[[0]])
    assert stats["category_16"] == 1
    if djpeg:
        assert djpeg_gray(djpeg,half,1,1,16) == expected
        stats["djpeg_reference"] = True
    standards.append(verify(c,stock,cli,historical,"lossless-category16-implicit32768",half,expected,
                            stats,"T.81 Annex H category 16 carries no additional bits."))
    return rows,standards


def lossless_refusals():
    packet,_,_ = lossless(11,7,[(1,1)],restart_rows=1)
    scan,frame,dri = (packet.index(bytes((255,tag))) for tag in (218,195,221))
    rst = packet.index(b"\xff\xd0")
    wide,_,_ = lossless(7,5,[(1,1)],precision=12)
    table = wide.index(b"\xff\xc4")
    def change(offset,value):
        return packet[:offset]+bytes([value])+packet[offset+1:]
    return {
        "lossless-predictor-zero":(change(scan+7,0),False),
        "lossless-predictor-eight":(change(scan+7,8),False),
        "lossless-se":(change(scan+8,63),False),
        "lossless-ah":(change(scan+9,16),False),
        "lossless-point-transform":(change(scan+9,8),False),
        "lossless-ac-selector":(change(scan+6,1),False),
        "lossless-quant-selector":(change(frame+12,1),False),
        "lossless-restart-not-whole-rows":(change(dri+5,10),True),
        "lossless-ordered-restart":(change(rst+1,209),True),
        "lossless-missing-explicit-high-depth-dc":(
            wide[:table]+wide[table+2+int.from_bytes(wide[table+2:table+4],"big"):],False),
    }
