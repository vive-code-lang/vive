"""Compare the checked YUV4MPEG2 reader and writer with FFmpeg 8.1.1."""

import argparse
import ctypes as ct
from fractions import Fraction
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixtures import REFERENCE, VIVE, compare_bytes, execute, verify_reference
from reference import REVISION, ROOT

SOURCE = Path(__file__).with_name("y4m.vive")
WORD, PTR, LEN = ct.c_uint64, ct.c_void_p, ct.c_size_t
RESULT = ct.POINTER(WORD)
SENTINEL = 0xdecafbad


class Checked:
    def __init__(self, folder, native):
        signatures = {"size":[WORD, WORD], "header":[PTR, LEN, PTR, LEN],
                      "frame":[PTR, LEN, WORD, WORD], "write_header":[PTR, LEN, *[WORD]*7],
                      "write_frame":[PTR, LEN], "select":[PTR, LEN, PTR, LEN],
                      "packet":[PTR, LEN, WORD, WORD, WORD], "seek":[WORD]*4,
                      "range":[PTR, LEN, WORD, WORD], "plane":[WORD]*3}
        sources = []
        for name in signatures:
            c = folder / f"{name}.c"
            with c.open("wb") as out:
                subprocess.run([native, "export", SOURCE, f"y4m_{name}", f"vive_y4m_{name}"],
                               stdout=out, check=True)
            sources.append(c)
        so = folder / "y4m.so"
        subprocess.run([os.environ.get("CC","cc"), "-std=c11", "-O3", "-shared", "-fPIC",
                        "-I", ROOT/"core/runtime", *sources, "-o", so], check=True)
        self.library = ct.CDLL(str(so))
        for name, args in signatures.items():
            f = getattr(self.library, f"vive_y4m_{name}")
            f.argtypes = [*args, RESULT]
            f.restype = ct.c_bool

    def call(self, name, *args, ok=True):
        out = WORD(SENTINEL)
        success = getattr(self.library, f"vive_y4m_{name}")(*args, ct.byref(out))
        assert success == ok, (name, ok, args[1:])
        if not success:
            assert out.value == SENTINEL
        return out.value

    def unpack(self, stream):
        meta = ct.create_string_buffer(28)
        pos = self.call("header", stream, len(stream), meta, len(meta))
        fields = struct.unpack("<7I", meta.raw)
        size = self.call("size", *fields[:2])
        output = bytearray()
        while pos < len(stream):
            offset = self.call("frame", stream, len(stream), pos, size)
            output.extend(stream[offset:offset+size])
            pos = offset+size
        return fields, bytes(output)

    def header(self, fields):
        buf = ct.create_string_buffer(128)
        length = self.call("write_header", buf, len(buf), *fields)
        return buf.raw[:length]

    def marker(self):
        buf = ct.create_string_buffer(6)
        length = self.call("write_frame", buf, len(buf))
        return buf.raw[:length]


def planes(w, h, index):
    output = bytearray()
    chroma = ((w+1)//2) * ((h+1)//2)
    for plane, size in enumerate((w*h, chroma, chroma)):
        cycle = bytes((13*i + 37*plane + 19*index) & 255 for i in range(256))
        output.extend((cycle * (size//256+1))[:size])
    if len(output) >= 6:
        output[-6:] = b"FRAME\n"  # a marker in pixels isn't a frame boundary
    return bytes(output)


def ffmpeg(exe, args, input=None):
    return execute([exe, "-nostdin", "-hide_banner", "-loglevel", "error", "-y",
                    "-filter_threads", "1", "-threads", "1", *args], input)


def raw_from(exe, src):
    return ffmpeg(exe, ["-f","yuv4mpegpipe","-i",src,"-map","0:v:0","-threads","1",
                        "-fps_mode","passthrough","-pix_fmt","yuv420p","-f","rawvideo","pipe:1"])


def inspect(ffprobe, src, fields, count, pts=None):
    w, h, n, d, an, ad, siting = fields
    info = json.loads(execute([ffprobe, "-v","error","-f","yuv4mpegpipe","-show_packets",
                               "-show_streams","-show_entries",
                               "stream=width,height,pix_fmt,field_order,chroma_location,sample_aspect_ratio,"
                               "r_frame_rate,time_base:packet=pts,duration,size","-of","json",src]))
    st = info["streams"][0]
    assert (st["width"], st["height"], st["pix_fmt"], st["field_order"]) == (w,h,"yuv420p","progressive")
    assert Fraction(st["r_frame_rate"]) == Fraction(n,d)
    assert Fraction(st["time_base"]) == Fraction(d,n)
    assert st.get("chroma_location") == ("left" if siting else "center"), st
    if an:
        assert Fraction(st["sample_aspect_ratio"].replace(":","/")) == Fraction(an,ad)
    else:
        assert st.get("sample_aspect_ratio","N/A") == "N/A"
    packets = info["packets"]
    assert len(packets) == count
    expect = w*h + 2*((w+1)//2)*((h+1)//2)
    assert [(p["pts"],p["duration"],int(p["size"])) for p in packets] == [
        (i,1,expect) for i in (range(count) if pts is None else pts)]


def differential(check, reference, probe, folder, cli):
    records = []
    for w,h,count,n,d,siting in [(2,2,1,25,1,0), (5,3,3,30000,1001,1),
                                  (4,5,3,24,1,0), (5,4,3,24,1,1), (321,241,67,24000,1001,1)]:
        fields = (w,h,n,d,0,0,siting)
        frames = [planes(w,h,i) for i in range(count)]
        raw = b"".join(frames)
        src = folder / f"{w}x{h}.y4m"
        ffmpeg(reference, ["-f","rawvideo","-pix_fmt","yuv420p","-video_size",f"{w}x{h}",
                           "-framerate",f"{n}/{d}","-i","pipe:0","-map","0:v:0","-threads","1",
                           "-chroma_sample_location","left" if siting else "center",
                           "-f","yuv4mpegpipe",src], raw)
        upstream = src.read_bytes()
        meta, output = check.unpack(upstream)
        assert meta == fields
        compare_bytes("FFmpeg file through Vive", output, raw)
        canonical = check.header(fields) + b"".join(check.marker()+p for p in frames)
        compare_bytes("Vive and FFmpeg complete mux outputs", canonical, upstream)
        compare_bytes("FFmpeg reads Vive mux output", raw_from(reference,src), raw)
        inspect(probe,src,fields,count)
        if cli:
            compare_bytes("standalone Vive Y4M file to rawvideo",
                          execute([cli,"-f","yuv4mpegpipe","-i",src,"-pix_fmt","yuv420p",
                                   "-f","rawvideo","-"]), raw)
            from_raw = [cli, "-f","rawvideo","-pix_fmt","yuv420p","-video_size",f"{w}x{h}",
                        "-framerate",f"{n}/{d}","-i","-","-chroma_sample_location",
                        "left" if siting else "center"]
            compare_bytes("standalone Vive rawvideo stdin to Y4M stdout",
                          execute([*from_raw,"-f","yuv4mpegpipe","-"],raw), upstream)
            if count == 3:
                compare_bytes("Vive mux stops after one complete frame",
                              execute([*from_raw,"-frames:v","1","-f","yuv4mpegpipe","-"],raw),
                              check.header(fields)+check.marker()+frames[0])
                compare_bytes("Vive demux stops before incomplete trailing material",
                              execute([cli,"-f","yuv4mpegpipe","-i","-","-frames:v","1","-f",
                                       "rawvideo","-"],upstream[:-1]),frames[0])
        records.append({"width":w,"height":h,"frames":count,"fps":[n,d],"chroma":siting,
                        "frame_bytes":len(frames[0]),"raw_bytes":len(raw)})

    # Reordering, extra spaces, a vendor extension, rational SAR, per-frame
    # tags and in-pixel marker bytes all occur together in this legal stream.
    fields = (17,11,60000,2002,4,3,0)
    frames = [planes(17,11,i) for i in range(3)]
    data = b"YUV4MPEG2  C420 Ip XPRODUCT=unit A4:3 H11 F60000:2002 W17\n"
    data += b"".join(marker+p for marker,p in zip([b"FRAME Xnumber=1\n",b"FRAME\n",
                                                   b"FRAME Xnumber=3 Xnote=ok\n"],frames))
    src = folder / "tagged.y4m"
    src.write_bytes(data)
    assert check.unpack(data) == (fields,b"".join(frames))
    compare_bytes("tagged FFmpeg frames", raw_from(reference,src),b"".join(frames))
    inspect(probe,src,fields,len(frames))
    if cli:
        compare_bytes("standalone Vive tagged stdin", execute([cli, "-f","yuv4mpegpipe","-i","-",
                          "-pix_fmt","yuv420p","-f","rawvideo","-"], data), b"".join(frames))
        # The OS closes the input pipe after these bytes; the final partial
        # frame or marker must report failure, preserving earlier whole frames.
        for corrupt, complete in [(data[:-1],frames[:2]),(data+b"FRAME Xtail",frames),
                                  (data+b"FRAME\n",frames),(data+b"BROKEN\n"+frames[0],frames)]:
            p = subprocess.run([cli,"-f","yuv4mpegpipe","-i","-","-f","rawvideo","-"],
                               input=corrupt,capture_output=True)
            assert p.returncode != 0
            compare_bytes("stdin truncation emits only whole frames",p.stdout,b"".join(complete))
        p = subprocess.run([cli,"-f","rawvideo","-pix_fmt","yuv420p","-video_size","17x11",
                            "-framerate","60000/2002","-i","-","-f","yuv4mpegpipe","-"],
                           input=frames[0]+frames[1][:-1],capture_output=True)
        assert p.returncode != 0
        compare_bytes("raw stdin truncation emits only whole frames",p.stdout,
                      check.header((17,11,60000,2002,0,0,0))+check.marker()+frames[0])
        # Keep stdin open. A one-frame request must finish without waiting for
        # the producer to close or supply the rest of a live stream.
        with subprocess.Popen([cli,"-f","yuv4mpegpipe","-i","-","-frames:v","1","-f","rawvideo","-"],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            try:
                proc.stdin.write(data[:data.index(b"FRAME Xnumber=1\n")]+b"FRAME\n"+frames[0])
                proc.stdin.flush()
                assert proc.wait(timeout=5) == 0
                compare_bytes("one-frame live pipe completes before EOF",proc.stdout.read(),frames[0])
            finally:
                proc.stdin.close()
                if proc.poll() is None:
                    proc.kill()
    canonical = folder/"tagged-remux.y4m"
    ffmpeg(reference, ["-f","yuv4mpegpipe","-i",src,"-map","0:v:0","-threads","1",
                       "-fps_mode","passthrough","-f","yuv4mpegpipe",canonical])
    compare_bytes("FFmpeg and Vive canonical headers with explicit SAR",
                  check.header(fields)+b"".join(check.marker()+p for p in frames), canonical.read_bytes())
    records.append({"width":17,"height":11,"frames":3,"fps":[60000,2002],"time_base":[1001,30000],"sar":[4,3],
                    "chroma":0,"frame_bytes":len(frames[0]),"frame_tags":True})

    # FFmpeg derives PTS from byte offsets divided by untagged packet size.
    # Long tags therefore skip ticks in tiny frames. Vive exposes the rational
    # time base and offsets; its rawvideo output carries no packet timestamps.
    fields = (1,1,30000,1001,0,0,0)
    tiny = [bytes((10+i,21+i,32+i)) for i in range(3)]
    data = check.header(fields)+b"".join(m+p for m,p in zip(
        [b"FRAME X12345678901234567890\n",b"FRAME\n",b"FRAME Xextra\n"],tiny))
    src = folder/"long-frame-tags.y4m"
    src.write_bytes(data)
    assert check.unpack(data) == (fields,b"".join(tiny))
    compare_bytes("long frame tag raw packets",raw_from(reference,src),b"".join(tiny))
    inspect(probe,src,fields,3,pts=[0,3,4])
    if cli:
        compare_bytes("standalone tiny frames with long tags",
                      execute([cli,"-f","yuv4mpegpipe","-i","-","-f","rawvideo","-"],data),b"".join(tiny))
    records.append({"width":1,"height":1,"frames":3,"fps":[30000,1001],"time_base":[1001,30000],
                    "chroma":0,"frame_bytes":3,"ffmpeg_packet_pts":[0,3,4],"frame_tags":True})
    return records


def boundaries(check):
    fields = (5,3,30000,1001,4,3,1)
    line = check.header(fields)
    raw = planes(5,3,0)
    full = line+b"FRAME\n"+raw
    fill = 128-len(line)-2
    longest = line[:-1]+b" X"+b"x"*fill+b"\n"
    assert len(longest)==128 and check.unpack(longest)[0]==fields
    marker = b"FRAME X"+b"x"*72+b"\n"
    assert len(marker)==80 and check.unpack(line+marker+raw)[1]==raw
    rejections = []
    bad = {
        "wrong magic":line.replace(b"YUV4MPEG2",b"YUV4MPEG3"),
        "no magic delimiter":line.replace(b" W",b"W"),
        "missing LF":line[:-1], "129-byte line":longest[:-1]+b"x\n",
        "interlaced":line.replace(b"Ip",b"It"), "PAL-DV siting":line.replace(b"C420mpeg2",b"C420paldv"),
        "unsupported subsampling":line.replace(b"C420mpeg2",b"C422"), "missing C":line.replace(b"C420mpeg2",b""),
        "missing F":line.replace(b"F30000:1001",b""),"zero FPS":line.replace(b"F30000:1001",b"F0:1"),
        "zero FPS denominator":line.replace(b"F30000:1001",b"F1:0"),
        "zero SAR denominator":line.replace(b"A4:3",b"A1:0"),"duplicate aspect":line.replace(b"A4:3",b"A4:3 A0:0"),
        "zero width":line.replace(b"W5",b"W0"),"size overflow":line.replace(b"W5",b"W2147483647"),
        "decimal outside int32":line.replace(b"H3",b"H4294967299"),
        "trailing numeric junk":line.replace(b"W5",b"W5q"),"control byte":line.replace(b"A4:3",b"Xab\x00c"),
    }
    for label, data in bad.items():
        output = ct.create_string_buffer(b"z"*28,28)
        check.call("header",data,len(data),output,len(output),ok=False)
        assert output.raw == b"z"*28
        rejections.append(label)
    for label, data, start, size in [
        ("joined frame tag",line+b"FRAMEX\n"+raw,len(line),27),
        ("wrong frame marker",line+b"TRAME\n"+raw,len(line),27),
        ("81-byte frame header",line+marker[:-1]+b"x\n"+raw,len(line),27),
        ("truncated payload",full[:-1],len(line),27),("marker EOF",line+b"FRAM",len(line),27),
        ("zero frame bytes",full,len(line),0),("offset overflow",full,2**64-1,27),
        ("stated payload overflow",full,len(line),2**64-1)]:
        check.call("frame",data,len(data),start,size,ok=False)
        rejections.append(label)
    for width,height in [(0,2),(2,0),(2**64-1,1),(1,2**64-1),(16384,32768)]:
        check.call("size",width,height,ok=False)
    # A failed writer cannot publish part of a header or marker.
    for fn,cap,values in [("write_header",len(line)-1,fields), ("write_frame",5,[])]:
        output = ct.create_string_buffer(b"z"*cap,cap)
        check.call(fn,output,cap,*values,ok=False)
        assert output.raw == b"z"*cap
    check.call("header",line,len(line),ct.create_string_buffer(27),27,ok=False)
    maximum = (1,1,2147483647,2147483646,2147483645,2147483644,0)
    assert check.unpack(check.header(maximum))[0] == maximum
    return rejections


def format_edges(check):
    fields = (5,3,30000,1001,4,3,0)
    line = check.header(fields)
    meta = ct.create_string_buffer(32)
    for rng, suffix in enumerate((b"", b" XCOLORRANGE=LIMITED", b" XCOLORRANGE=FULL")):
        text = line[:-1]+suffix+b"\n"
        assert check.call("select",text,len(text),meta,len(meta)) == len(text)
        assert struct.unpack("<8I",meta.raw) == (*fields,rng)
        dst = ct.create_string_buffer(line,128)
        length = check.call("range",dst,len(text),len(line),rng)
        compare_bytes("explicit AVFormat color range",dst.raw[:length],text)
        if rng:
            dst = ct.create_string_buffer(line,128)
            check.call("range",dst,len(text)-1,len(line),rng,ok=False)
            compare_bytes("short color extension preserves header",dst.value,line)
    for other in (line.replace(b"Ip",b"It"), line.replace(b"C420jpeg",b"C422"),
                  line.replace(b"C420jpeg",b"C420paldv"),line[:-1]+b" XCOLORRANGE=FUTURE\n"):
        assert check.call("select",other,len(other),meta,len(meta)) == 0
    for i,rows,cols in [(0,3,5),(1,2,3),(2,2,3)]:
        assert check.call("plane",5,3,i)==(rows<<32)|cols
    check.call("plane",5,3,3,ok=False)
    base, pos, size = 41, (1<<55)+37, 27
    marker = b"FRAME Xoffset\n"
    ticks = (pos-base)//(size+6)
    assert check.call("packet", marker,len(marker),base,pos,size)==ticks
    assert check.call("seek",base,size,ticks,0)==base+ticks*(size+6)
    assert check.call("seek",base,size,ticks,1)==base+(ticks-1)*(size+6)
    assert check.call("seek",base,size,0,1)==base
    check.call("packet",marker,len(marker),100,99,size,ok=False)
    check.call("seek",(1<<63)-2,size,1,0,ok=False)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reference",type=Path,default=REFERENCE)
    p.add_argument("--ffprobe",type=Path)
    p.add_argument("--native-c",type=Path,default=ROOT/"core/.lake/build/bin/nativeC")
    p.add_argument("--vive",type=Path,default=VIVE)
    p.add_argument("--no-cli",action="store_true",help="check native exports without the standalone command")
    p.add_argument("--report",type=Path)
    args = p.parse_args()
    version = verify_reference(args.reference)[0]
    with tempfile.TemporaryDirectory(prefix="vive-y4m-") as tmp:
        folder = Path(tmp)
        checked = Checked(folder, args.native_c)
        bad = boundaries(checked)
        format_edges(checked)
        rows = differential(checked,args.reference,args.ffprobe or args.reference.with_name("ffprobe"),
                            folder,None if args.no_cli else args.vive)
    if args.report:
        args.report.write_text(json.dumps({"reference_revision":REVISION,"ffmpeg":version,
            "streams":rows,"strict_rejections":bad,"standalone_checked":not args.no_cli},indent=2)+"\n")
    print(f"YUV4MPEG2: {len(rows)} byte- and timing-checked streams, {sum(r['frames'] for r in rows)} frames, "
          f"{len(bad)} malformed stream/frame cases and checked buffer limits.")


if __name__ == "__main__":
    main()
