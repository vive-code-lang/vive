"""Qualify native four-component DCT and measure the high-depth alpha boundary."""
import array
from pathlib import Path
import struct
import subprocess

from adobe_check import relabel
from jpeg_fixtures import make, segment
from lossless_fixtures import lossless
from progressive_fixtures import make_progressive

LIBJPEG = "4e151a4ad91001b3aa8c2ece2205c15f487ce320"
FORMATS = {1:"yuvj444p",3:"yuvj420p",9:"abgr",15:"yuva444p",23:"yuva420p",24:"yuva444p16le",25:"yuva420p16le"}
FULL=[(1,1)]*4
FULL_K=[(2,2),(1,1),(1,1),(2,2)]
SMALL_K=[(2,2),(1,1),(1,1),(1,1)]


def expand(plane,w,h,cw,ch):
    rows=[]
    for y in range(h):
        top,bottom=(y,y) if h==ch else (y//2,min(ch-1,(y+1)//2))
        for x in range(w):
            left,right=(x,x) if w==cw else (x//2,min(cw-1,(x+1)//2))
            a=(plane[top*cw+left]+plane[top*cw+right])//2
            b=(plane[bottom*cw+left]+plane[bottom*cw+right])//2
            rows.append((a+b)//2)
    return rows


def samples(data,bits):
    if bits<=9:
        return list(data)
    return [v for v, in struct.iter_unpack("<H",data)]


def frame_header(packet):
    at=2
    while packet[at+1] not in (192,193,194,195):
        at+=2+int.from_bytes(packet[at+2:at+4],"big")
    segment=packet[at+4:at+2+int.from_bytes(packet[at+2:at+4],"big")]
    return {"marker":"SOF"+str(packet[at+1]-192),"precision":segment[0],
            "components":[{"id":segment[i],"sampling":[segment[i+1]>>4,segment[i+1]&15],
                           "quantizer":segment[i+2]} for i in range(6,len(segment),3)]}


def fourth_oracle(c,stock,cli,historical,name,packet,bits,detail,ideal=None,subalpha=False):
    w,h,l,n=c.metadata(packet)
    fmt=FORMATS[l]
    actual,used=c.pixels(packet+b"\xff\xd8",n)
    assert used==len(packet)
    c.pixels(packet,n-1,valid=False)
    ref=stock.decode(packet,fmt)
    assert ref.returncode==0 and ref.stdout==actual,name
    info=stock.probe()
    assert (info["pix_fmt"],info["width"],info["height"]) == (fmt,w,h),name
    portable,_=c.pixels(packet,n,method=2)
    simple=stock.decode(packet,fmt,"simple")
    assert simple.returncode==0 and simple.stdout==portable,name
    step=1 if bits<=9 else 2
    header=frame_header(packet)
    assert header["precision"]==bits
    row={"name":name,"process":"Four-component DCT and component identifiers","stock_stream":info,
         "frame_header":header,"sample_precision":bits,"raw_bytes":n,"bytes_consumed":used,"detail":detail,
         "stock_pixels":{"samples":n//step,"different":0,"max_abs":0,"sum_abs":0}}
    if l in (15,23,24,25):
        alpha=samples(actual[-w*h*step:],bits)
        assert min(alpha)<max(alpha) and (bits==8 or not any(a&15 for a in alpha))
        row["fourth_channel_range"]=[min(alpha)>>(4 if bits>8 else 0),max(alpha)>>(4 if bits>8 else 0)]
    if ideal is not None:
        raw=samples(ideal,bits)
        if subalpha:
            cw,ch=(w+1)//2,(h+1)//2
            raw=raw[:-cw*ch]+expand(raw[-cw*ch:],w,h,cw,ch)
        equation,_=c.pixels(packet,n,method=1)
        eq=samples(equation,bits)
        assert len(eq)==len(raw)
        shift=4 if bits==12 else 0
        error=max(abs((a>>shift)-(b>>shift)) for a,b in zip(eq,raw))
        assert error<=1,(name,error)
        row["equation_vs_known_components_max_abs"]=error
    if cli:
        row["cli"]=cli.frames(packet,fmt,actual)
    if historical:
        row["historical_cli"]=historical.frames(packet,fmt,actual,valid=False)
    return row


def build_encoder(build,cc,work):
    home=next(line.split("=",1)[1] for line in (build/"CMakeCache.txt").read_text().splitlines()
              if line.startswith("CMAKE_HOME_DIRECTORY:INTERNAL="))
    fixture=work/"four-component-libjpeg"
    result=subprocess.run([cc,"-std=c11","-O2","-I",Path(home)/"src","-I",build,
        Path(__file__).with_name("four_component_fixture.c"),build/"libjpeg.a","-lm","-o",fixture],capture_output=True)
    assert result.returncode==0,result.stderr.decode()
    return fixture


def alpha_boundary(c,stock):
    w,h=19,23
    # The fourth scan is noninterleaved. Keep its complete entropy, quantizers,
    # DC/AC tables and restart interval, but present it alone in a gray JPEG.
    # This obtains the actual fourth component before any enlargement.
    rows={}
    for bits in (8,12):
        packet,_,_=make(w,h,SMALL_K,precision=bits,sof=193 if bits==12 else 192,
                         scans=[[0],[1],[2],[3]],restart=2)
        cw,ch=(w+1)//2,(h+1)//2
        header=bytearray(b"\xff\xd8")
        pos=2
        while packet[pos+1]!=218:
            end=pos+2+int.from_bytes(packet[pos+2:pos+4],"big")
            tag=packet[pos+1]
            if tag in (196,219,221):
                header.extend(packet[pos:end])
            elif tag in (192,193):
                component=packet[end-3:end]
                header.extend(segment(tag,struct.pack(">BHHB",bits,ch,cw,1)+bytes((component[0],17,component[2]))))
            pos=end
        last=packet.rindex(b"\xff\xda")
        assert packet[last+4:last+6]==bytes((1,4))
        gray=bytes(header)+packet[last:]
        source=stock.decode(gray,"gray16le" if bits==12 else "gray")
        target=stock.decode(packet,"yuva420p16le" if bits==12 else "yuva420p")
        assert source.returncode==target.returncode==0
        physical=samples(source.stdout,bits)
        alpha=samples(target.stdout,bits)[-w*h:]
        expected=expand(physical,w,h,cw,ch)
        dif=[i for i,(a,b) in enumerate(zip(alpha,expected)) if a!=b]
        assert (bits==12)==bool(dif),(bits,len(dif))
        first=dif[0] if dif else None
        rows[str(bits)]={"frame":[w,h],"coded_alpha":[cw,ch],"coded_samples":len(physical),
            "expanded_samples":w*h,"stock_different_from_component_interpolation":len(dif),
            "first_difference":None if first is None else {"x":first%w,"y":first//w,
                "stock_storage_word":alpha[first],"interpolated_word":expected[first]}}
        if bits==8:
            assert c.pixels(packet,len(target.stdout))[0]==target.stdout
        else:
            c.metadata(packet,False)
            c.pixels(packet,len(target.stdout),False)
    return rows


def cases(c,stock,cli,historical,build,cc,work):
    rows=[]
    def add(name,factors,encoding,labels,transform,bits,scans=None):
        if encoding=="progressive":
            packet,ideal,stats=make_progressive(27,21,factors,precision=bits,restart=2)
        else:
            packet,ideal,stats=make(27,21,factors,precision=bits,sof=193 if bits==12 else 192,
                                     scans=scans,restart=2,wide=bits==12)
        packet=relabel(packet,labels,transform)
        rows.append(fourth_oracle(c,stock,cli,historical,name,packet,bits,stats,ideal,
                                  subalpha=factors==SMALL_K))
    add("alpha-444",FULL,"sequential",b"\1\2\3\4",None,8)
    add("alpha-permuted-scan-ids",FULL,"sequential",b"\xfa\2\x81\x41",None,8,[[3],[0,2],[1]])
    add("alpha-444-progressive",FULL,"progressive",b"\1\2\3\4",1,8)
    add("alpha-420",FULL_K,"sequential",b"\1\2\3\4",None,8)
    add("alpha-420-small-k",SMALL_K,"sequential",b"\1\2\3\4",None,8)
    add("alpha-420-small-k-progressive",SMALL_K,"progressive",b"\1\2\3\4",1,8)
    add("alpha-12-444",FULL,"sequential",b"\1\2\3\4",None,12)
    add("alpha-12-cmyk",FULL,"sequential",b"CMYK",None,12)
    add("alpha-12-ycck-progressive",FULL,"progressive",b"\1\2\3\4",2,12)
    add("alpha-12-420-cmyk",FULL_K,"sequential",b"\1\2\3\4",0,12)
    add("alpha-12-420-progressive",FULL_K,"progressive",b"\x13\xa1\x79\xde",None,12)
    # This tuple begins with R but does not spell RGB. Stock retains YCbCr.
    add("arbitrary-three-ids-beginning-R",[(1,1)]*3,"sequential",b"R\x05z",None,8)
    pkt,ideal,stats=lossless(21,17,FULL,precision=9,predictor=6,restart_rows=3)
    rows.append(fourth_oracle(c,stock,cli,historical,"lossless-nine-bit-arbitrary-ids",
                              relabel(pkt,b"\xf9\0H\x11",None),9,stats,ideal))
    if build:
        fixture=build_encoder(build.resolve(),cc,work)
        for bits,ycck,ss,progressive,marked in [(8,0,0,0,0),(8,0,1,1,0),(12,0,0,1,1),
                                                (12,0,1,0,0),(12,1,1,1,1),(12,1,0,0,1)]:
            raw=[(i*53+(i//9)*193+(i*i//11)*7)%(1<<bits) for i in range(37*31*4)]
            raw=bytes(raw) if bits==8 else array.array("H",raw).tobytes()
            args=(bits,ycck,ss,progressive,marked)
            packet=subprocess.check_output([fixture,*map(str,args)],input=raw)
            detail={"external_encoder":"libjpeg-turbo","source_revision":LIBJPEG,"encoder_argument_order":
                    ["precision","YCCK","420","progressive","Adobe_marker"],"arguments":args}
            rows.append(fourth_oracle(c,stock,cli,historical,"libjpeg-four-"+ "".join(map(str,args)),
                                      packet,bits,detail))
    return rows,alpha_boundary(c,stock)
