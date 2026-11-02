"""Compare complete output on the nine retained images, with file and pipe transport."""
from pathlib import Path
import json
import subprocess
import argparse
import hashlib
import urllib.request

HERE = Path(__file__).resolve().parent
def call(cmd,input=None):
    z=subprocess.run(cmd,input=input,capture_output=True)
    assert z.returncode==0,(cmd,z.stderr[-1200:])
    return z.stdout
def grade(origin, products, data, inputs):
    rows=[]
    for item in inputs:
        path=data/item['name']
        group=path.parent.name
        fmt={'lena-gray8.png':'gray','lena-rgb24.png':'gbrp','lena-rgb48.png':'gbrp16be','lena-rgba64.png':'gbrap16be'}.get(path.name)
        expected={}
        for arm in ('stock','first','final'):
            p=products/origin/arm
            for medium in ('file','stdin'):
                src=str(path) if medium=='file' else 'pipe:0'
                payload=None if medium=='file' else path.read_bytes()
                dec=['-f','fits'] if group=='fits' else (['-f',('image2' if medium=='file' else 'image2pipe'),'-c:v','png'] if group=='png1' else ['-f','gif'])
                if path.name=='file008.fits':dec+=['-blank_value','65535']
                head=[p/'ffmpeg','-nostdin','-v','error','-threads','1']
                if group=='fits':
                    stages={'raw':call(head+dec+['-i',src,'-c:v','rawvideo','-pix_fmt','gray16le','-vf','scale','-threads','1','-f','rawvideo','pipe:1'],payload),
                            'probe':call([p/'ffprobe','-v','error','-f','fits','-show_packets','-show_frames','-show_entries',
                                        'packet=size,duration,flags:frame=width,height,pix_fmt:frame_tags','-of','json',src],payload)}
                else:
                    fmt=fmt or 'gbrap'
                    fits=call(head+dec+['-i',src,'-c:v','fits','-pix_fmt',fmt,'-threads','1','-f','fits','pipe:1'],payload)
                    decoded=call(head+['-f','fits','-i','pipe:0','-c:v','rawvideo','-pix_fmt',fmt,'-threads','1','-f','rawvideo','pipe:1'],fits)
                    stages={'encoded':fits,'decoded':decoded}
                for name,thing in stages.items():
                    if arm=='stock' and medium=='file':expected[name]=thing
                    assert thing==expected[name],(origin,path.name,arm,medium,name,len(thing),len(expected[name]))
                rows.append(dict(input=path.relative_to(data).as_posix(),bytes=path.stat().st_size,arm=arm,medium=medium,
                                 outputs={k:len(v) for k,v in stages.items()}))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--samples", type=Path, required=True)
    parser.add_argument("--fetch", action="store_true", help="download missing original FFmpeg FATE samples")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    media = json.loads((HERE/"acceptance-inputs.json").read_text())
    for item in media:
        path = args.samples/item["name"]
        if args.fetch and not path.is_file():
            path.parent.mkdir(parents=True, exist_ok=True)
            urllib.request.urlretrieve(item["url"], path)
        if hashlib.sha256(path.read_bytes()).hexdigest() != item["sha256"]:
            raise ValueError(f"original input differs: {item['name']}")
    products = args.cache/"historical/reservation-products/fits-controller"
    reports = {origin:grade(origin, products, args.samples, media) for origin in ("official", "git")}
    args.out.write_text(json.dumps(reports, indent=2)+"\n")
    print({origin:len(rows) for origin, rows in reports.items()})


if __name__ == "__main__":
    main()
