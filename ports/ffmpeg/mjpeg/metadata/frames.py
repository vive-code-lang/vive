"""Compare side data delivered by one public decoder over consecutive JPEG images."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from upstream.avclient import client_link


def client(build, exe, objects=()):
    cmd=client_link(build)
    cmd[cmd.index("ffprobe_g")]=str(exe)
    cmd[1:1]=["-O2","-I.","-Isrc",HERE/"frame.c"]
    at=cmd.index("-lavcodec")
    cmd[at:at]=objects
    subprocess.run(cmd,cwd=build,check=True)
    return exe


def segment(code, body):
    return bytes([255,code])+(len(body)+2).to_bytes(2,"big")+body


def stripped(image):
    assert image.startswith(b"\xff\xd8")
    at, kept=2,bytearray(image[:2])
    while at < len(image):
        assert image[at]==255
        tag=image[at+1]
        if tag==0xda:
            return bytes(kept)+image[at:]
        end=at+2+int.from_bytes(image[at+2:at+4],"big")
        if tag!=0xfe and not 0xe0<=tag<=0xef:
            kept.extend(image[at:end])
        at=end
    raise ValueError("seed has no JPEG scan")


def grade(stock, selected, seed, work):
    def icc(n,total,data):
        return segment(0xe2,b"ICC_PROFILE\0"+bytes([n,total])+data)
    def jps(layout,flags):
        return segment(0xe3,b"_JPSJPS_\0\x06\0"+bytes([flags,layout,1]))
    def jfif(n,d):
        return segment(0xe0,b"JFIF\0\1\2\0"+n.to_bytes(2,"big")+d.to_bytes(2,"big")+b"\0\0")
    exif=segment(0xe1,b"Exif\0\0"+bytes.fromhex("49492a0008000000010012010300010000000600000000000000"))
    profile=bytes(range(37)); a,b,c=profile[:7],profile[7:24],profile[24:]
    markers={
        "icc":icc(2,3,b)+icc(1,3,a)+icc(2,3,b"duplicate")+icc(3,3,c),
        "incomplete":icc(2,3,b), "changed-count":icc(1,2,a)+icc(2,3,b"wrong")+icc(2,2,c),
        "invalid":icc(0,2,b"bad")+icc(5,1,b"bad")+icc(1,1,profile),
        "exif":exif, "duplicate-exif":exif+exif, "bad-exif":segment(0xe1,b"Exif\0\0invalid")+exif,
        "stereo":jps(2,4), "inverted":jps(3,0), "replace":jps(1,4)+jps(2,0),
        "aspect":jfif(3,2), "zero-aspect":jfif(0,3), "limited":segment(0xfe,b"CS=ITU601\n"),
        "multiscope":segment(0xfe,b"MULTISCOPE II\0ignored"), "plain":b"",
    }
    image=stripped(seed.read_bytes());files=[]
    for name,headers in markers.items():
        path=work/(name+".jpg");path.write_bytes(image[:2]+headers+image[2:]);files.append(path)
    before,after=(subprocess.check_output([exe,*files],text=True).splitlines() for exe in (stock,selected))
    assert before==after
    rows=dict(zip(markers,after,strict=True))
    assert rows["icc"].split()[6]==profile.hex() and rows["incomplete"].split()[6]=="-"
    assert rows["changed-count"].split()[6]==(a+c).hex() and rows["invalid"].split()[6]==profile.hex()
    assert rows["exif"].split()[7]!="-" and rows["duplicate-exif"].split()[7]==rows["exif"].split()[7]
    assert rows["inverted"].split()[-1].endswith("/1") and rows["stereo"].split()[-1].endswith("/0")
    assert rows["aspect"].split()[5]=="3/2" and rows["zero-aspect"].split()[5]=="0/1"
    assert rows["plain"].split()[6:]==["-","-","-"]
    return rows


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("stock","vive","seed","work"):
        p.add_argument("--"+name,type=Path,required=True)
    a=p.parse_args();work=a.work.resolve();work.mkdir(parents=True,exist_ok=True)
    print(len(grade(client(a.stock.resolve(),work/"stock"),client(a.vive.resolve(),work/"vive"),a.seed,work)),
          "public packets")
