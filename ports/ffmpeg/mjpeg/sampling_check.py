"""Qualify native JPEG chroma sampling and FFmpeg's limited-range comment."""
import subprocess

from jpeg_fixtures import make, segment
from lossless_fixtures import lossless
from progressive_fixtures import make_progressive

LIBJPEG = "4e151a4ad91001b3aa8c2ece2205c15f487ce320"
PHOTO = {"testorig.ppm":f"https://raw.githubusercontent.com/libjpeg-turbo/libjpeg-turbo/{LIBJPEG}/testimages/testorig.ppm"}
FORMATS = {1:"yuvj444p",2:"yuvj422p",3:"yuvj420p",16:"yuvj440p",17:"yuvj411p",
           18:"yuv444p",19:"yuv422p",20:"yuv420p",21:"yuv440p",22:"yuv411p"}
FACTORS = {"444":(1,1),"422":(2,1),"420":(2,2),"440":(1,2),"411":(4,1)}


def check(c,stock,cli,historical,name,packet,expected_fmt,detail,ideal=None,lossless_mode=False,neutral=None):
    w,h,layout,size = c.metadata(packet)
    assert FORMATS[layout] == expected_fmt, (name,layout,expected_fmt)
    chroma = expected_fmt.removeprefix("yuv").removeprefix("j").removesuffix("p")
    hs,vs = FACTORS[chroma]
    assert size == w*h + 2*((w+hs-1)//hs)*((h+vs-1)//vs)
    actual,used = c.pixels(packet+b"\xff\xd8",size)
    assert used == len(packet)
    c.pixels(packet,size-1,valid=False)
    ref = stock.decode(packet,expected_fmt)
    assert ref.returncode==0 and ref.stdout == actual,name
    probe=stock.probe()
    assert (probe["width"],probe["height"],probe["pix_fmt"],probe["color_range"]) == (
        w,h,expected_fmt,"pc" if "j" in expected_fmt else "tv"), (name,probe)
    portable,used = c.pixels(packet,size,method=2)
    simple=stock.decode(packet,expected_fmt,"simple")
    assert used==len(packet) and simple.returncode==0 and portable==simple.stdout,name
    data={"name":name,"process":"Native JPEG sampling and range","sample_precision":8,"stock_stream":probe,
          "bytes_consumed":used,"raw_bytes":size,"detail":detail,
          "stock_pixels":{"samples":size,"different":0,"max_abs":0,"sum_abs":0}}
    if ideal is not None:
        equation,_ = c.pixels(packet,size,method=1)
        difference=max(abs(a-b) for a,b in zip(equation,ideal))
        assert len(ideal)==size and difference <= (0 if lossless_mode else 1), (name,difference)
        data["equation_vs_independent_max_abs"]=difference
        if lossless_mode:
            assert ideal==actual,name
    if neutral is not None:
        counterpart=stock.decode(neutral,"yuvj"+chroma+"p")
        assert counterpart.returncode==0 and counterpart.stdout==actual,name
        data["same_entropy_full_range_bytes_equal"]=True
    if cli:
        data["cli"]=cli.frames(packet,expected_fmt,actual)
        if name in ("sampling-440-baseline-full","stock-ljpeg-limited-420"):
            other="yuv"+("" if "j" in expected_fmt else "j")+chroma+"p"
            data["other_range_cli_refusal"]=cli.frames(packet,other,b"",valid=False)
    if historical:
        # Historical DCT supports the ordinary full-range shapes.
        valid = expected_fmt in ("yuvj444p","yuvj422p","yuvj420p") and b"\xff\xc0" in packet[:packet.index(b"\xff\xda")]
        reference,_=c.pixels(packet,size,method=1) if valid else (None,None)
        data["historical_cli"]=historical.frames(packet,expected_fmt,reference,valid=valid)
    return data


def cases(c,stock,cli,historical,samples,cjpeg):
    rows=[]
    for kind in ("440","411"):
        fac=[FACTORS[kind],(1,1),(1,1)]
        for method in ("baseline","progressive","lossless"):
            if method=="baseline":
                packet,ideal,stats=make(27,19,fac,scans=[[2],[1],[0]],restart=3)
            elif method=="progressive":
                packet,ideal,stats=make_progressive(27,19,fac,restart=2)
            else:
                packet,ideal,stats=lossless(27,19,fac,predictor=7,restart_rows=1)
            for limited in (False,True):
                labeled=packet[:2]+segment(254,b"CS=ITU601\0")+packet[2:] if limited else packet
                fmt="yuv"+("" if limited else "j")+kind+"p"
                name=f"sampling-{kind}-{method}-"+("limited" if limited else "full")
                rows.append(check(c,stock,cli,historical,name,labeled,fmt,stats,ideal,method=="lossless",
                                  packet if limited else None))
    # Every packet below has the same entropy; only the COM payload or its
    # position changes. The pinned decoder freezes its range decision at SOF.
    neutral,ideal,_=make(19,13,[(2,1),(1,1),(1,1)])
    for name,comment,late,limited in [
            ("exact",b"CS=ITU601",False,True),("LF",b"CS=ITU601\n",False,True),
            ("nul-tail",b"CS=ITU601\0suffix",False,True),("suffix",b"CS=ITU601x",False,False),
            ("late",b"CS=ITU601\0",True,False)]:
        at=neutral.index(b"\xff\xda") if late else 2
        packet=neutral[:at]+segment(254,comment)+neutral[at:]
        rows.append(check(c,stock,cli,historical,"range-comment-"+name,packet,"yuv422p" if limited else "yuvj422p",
                          {"comment_hex":comment.hex(),"after_sof":late},ideal,neutral=neutral))
    # Real stock MJPEG and lossless encoders emit their own range comments.
    w,h=37,31
    for kind in ("444","422","420"):
        hs,vs=FACTORS[kind]
        n=w*h+2*((w+hs-1)//hs)*((h+vs-1)//vs)
        raw=bytes(16+(i*53+i*i//73)%210 for i in range(n))
        fmt="yuv"+kind+"p"
        for enc in ("mjpeg","ljpeg"):
            packet=subprocess.check_output([stock.ffmpeg,"-v","error","-f","rawvideo","-pixel_format",fmt,
                "-video_size",f"{w}x{h}","-i","pipe:0","-frames:v","1","-c:v",enc,"-pix_fmt",fmt,
                "-strict","unofficial","-threads","1","-f","image2pipe","pipe:1"],input=raw)
            comment=segment(254,b"CS=ITU601\0")
            assert packet.count(comment)==1 and packet.index(comment)<packet.index(b"\xff\xda")
            neutral=packet.replace(comment,b"",1)
            rows.append(check(c,stock,cli,historical,f"stock-{enc}-limited-{kind}",packet,fmt,
                              {"encoder":enc,"source_format":fmt},raw if enc=="ljpeg" else None,
                              enc=="ljpeg",neutral))
    if samples and cjpeg:
        image=samples/"testorig.ppm"
        for kind in ("440","411"):
            hs,vs=FACTORS[kind]
            factor=f"{hs}x{vs},1x1,1x1"
            for progressive in (False,True):
                options=["-progressive"] if progressive else []
                packet=subprocess.check_output([cjpeg,"-sample",factor,"-quality","83",*options,image])
                name=f"libjpeg-photo-{kind}-"+("progressive" if progressive else "baseline")
                rows.append(check(c,stock,cli,historical,name,packet,"yuvj"+kind+"p",
                                  {"source":PHOTO["testorig.ppm"],"encoder":"cjpeg","sampling":factor,
                                   "progressive":progressive,"quality":83}))
    return rows


def refusals():
    return {"unsupported-12bit-"+name:(make(11,9,[factor,(1,1),(1,1)],precision=12,sof=193)[0],False)
            for name,factor in (("440",(1,2)),("411",(4,1)))}
