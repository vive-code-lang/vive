#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Stage the original FATE and CharLS sources used by the video-product receivers."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
FATE={
    "george-insect-rgb-baseline.jpg":"jpg/george-insect-rgb-baseline.jpg",
    "scenwin.mjpg":"smjpeg/scenwin.mjpg","mjpeg_field_order.avi":"mjpeg/mjpeg_field_order.avi",
    "m1.mxg":"mxpeg/m1.mxg","4.jls":"jpegls/4.jls","128.jls":"jpegls/128.jls",
    "ilv0_rst.jls":"jpegls/ilv0_rst.jls","ilv1_rst.jls":"jpegls/ilv1_rst.jls",
    "CVMANL2_TOSHIBA_B.264":"h264-conformance/CVMANL2_TOSHIBA_B.264",
    "CAMANL2_TOSHIBA_B.264":"h264-conformance/CAMANL2_TOSHIBA_B.264",
    "camp_mot_mbaff0_full.26l":"h264-conformance/camp_mot_mbaff0_full.26l",
}
CHARLS={**{f"{n}.jls":f"test/conformance/{n}.jls" for n in ("t8c1e0","t16e0","t8c2e0","t8c2e3")},
        **{f"{n}.jls":f"unittest/{n}.jls" for n in ("test8_ilv_sample_rm_7","test8_ilv_sample_rm_300")}}
MIRROR="https://raw.githubusercontent.com/luke-cha/fate-suite/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/image/mjpeg/"
MIRROR_NAMES={"george-insect-rgb-baseline.jpg":"george-insect-rgb-baseline.jpeg","scenwin.mjpg":"scenwin.jpeg",
              "mjpeg_field_order.avi":"mjpeg_field_order.jpeg"}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--fate",type=Path,help="original FFmpeg FATE suite root")
    p.add_argument("--charls",type=Path,help="CharLS 2.4.2 source checkout")
    p.add_argument("--fetch",action="store_true",help="retrieve missing upstream fixtures")
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True);sources={}
    for name,rel in {**FATE,**CHARLS}.items():
        root=a.fate if name in FATE else a.charls
        dest=a.out/name
        urls=["https://fate-suite.ffmpeg.org/"+rel] if name in FATE else [
            "https://raw.githubusercontent.com/team-charls/charls/2.4.2/"+rel]
        if name in MIRROR_NAMES:
            urls.insert(0,MIRROR+MIRROR_NAMES[name])
        if root and (root/rel).is_file():
            shutil.copyfile(root/rel,dest)
        elif not dest.is_file():
            if not a.fetch:
                raise FileNotFoundError(f"{name}: supply its FATE/CharLS tree or pass --fetch")
            tmp=dest.with_suffix(dest.suffix+".part")
            for url in urls:
                r=subprocess.run(["curl","-fLsS","--retry","2","--connect-timeout","12","--max-time","90",
                                  url,"-o",tmp])
                if r.returncode==0:
                    tmp.replace(dest);break
            else:
                raise RuntimeError(f"could not retrieve {name}")
        sources[name]={"upstream":rel,"sources":urls,"bytes":dest.stat().st_size}
    for file in sorted((HERE/"fixtures").glob("*.h264")):
        shutil.copyfile(file,a.out/file.name)
        sources[file.name]={"source":"six packets cropped from the retained generated H.264 motion corpus",
                            "bytes":file.stat().st_size}
    (a.out/"sources.json").write_text(json.dumps(sources,indent=2)+"\n")

if __name__=="__main__":
    main()
