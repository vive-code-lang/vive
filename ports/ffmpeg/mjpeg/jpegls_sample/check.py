"""Compare sample, line and plane interleave with CharLS and the original FFmpeg."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mjpeg.jpegls_state.media import decode, decoder_rows, reference, run


def generated(encoder, decoder, product, directory, charls):
    photograph = (charls/"test/conformance/test8.ppm").read_bytes().split(b"\n",3)[3]
    rows = []
    layouts = [(1,1), (1,41), (2,17), (7,15), (31,9), (127,17), (256,256), (8191,4)]
    for width,height in layouts:
        for bits,near in ((4,0),(8,0),(8,1),(8,3)):
            n = width*height
            if width == 256:
                data = photograph
            elif width == 8191:
                data = bytes(([0]*3 if x%4093 else [0,199,2])[c] for x in range(n) for c in range(3))
            else:
                data = bytes((x*3+y*13+c*71) & 255 for y in range(height) for x in range(width) for c in range(3))
            if bits < 8:
                data = bytes(v >> (8-bits) for v in data)
            film = directory/f"{width}x{height}-{bits}-{near}.jls"
            encoded = subprocess.check_output([encoder,str(width),str(height),str(bits),str(near)],input=data)
            film.write_bytes(encoded)
            info, error, picture = reference(decoder,film)
            assert info and info["mode"] == 2 and info["near"] == near, (film,error)
            result = decode(product,film,"rgb24")
            assert result[:2] == (0,picture), (film,result[0],len(result[1]),result[2])
            delta = max(abs(a - (b >> (8-bits))) for a,b in zip(data,picture))
            assert len(picture)==len(data) and delta<=near, (film,delta)
            rows.append(dict(width=width,height=height,bits=bits,near=near,encoded_bytes=len(encoded),
                             decoded_bytes=len(picture),max_sample_error=delta))
    return rows


def truncated(product, charls):
    rows=[]
    for filename in ("t8c2e0.jls","t8c2e3.jls"):
        original=(charls/"test/conformance"/filename).read_bytes()
        scan=original.index(b"\xff\xda")
        entropy=scan+2+int.from_bytes(original[scan+2:scan+4],"big")
        points=sorted({0,1,2,scan,entropy-1,entropy,entropy+1,entropy+7,len(original)//4,
                       len(original)//2,len(original)-4,len(original)-2,len(original)-1,len(original)})
        for size in points:
            for strict in (False,True):
                args = ["-err_detect","explode"] if strict else []
                args += ["-f","image2pipe","-c:v","jpegls","-i","pipe:0","-map","0:v:0",
                         "-c:v","rawvideo","-threads","1","-f","rawvideo","pipe:1"]
                result=run(product,args,original[:size])
                assert result[0]>=0 and b"Sanitizer" not in result[2] and b"runtime error:" not in result[2], (filename,size,result[2])
                if size==len(original):
                    assert result[:2]==decode(product,charls/"test/conformance"/filename,"rgb24")[:2]
                rows.append(dict(file=filename,size=size,strict=strict,status=result[0],picture_bytes=len(result[1])))
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock","vive","fate","charls","reference","encoder","work"):
        p.add_argument("--"+arg, required=True,type=Path)
    a=p.parse_args()
    a.work.mkdir(parents=True,exist_ok=True)
    products=[b/"ffmpeg" for b in (a.stock,a.vive)]
    corpus=decoder_rows(products,a.fate,a.charls,a.reference,sample_interleave=True)
    changed=[r for r in corpus if r["stock_output_differs"]]
    assert len(changed)==4 and all(r["different_reference_bytes"]==0 for r in changed)
    rows=dict(originals=corpus,independent=generated(a.encoder,a.reference,products[1],a.work,a.charls),
              truncated=truncated(products[1],a.charls))
    (a.work/"results.json").write_text(json.dumps(rows,indent=2)+"\n")
    print(len(corpus),"originals,",len(rows["independent"]),"independent encodes,",len(rows["truncated"]),"truncated file/strict cases")
