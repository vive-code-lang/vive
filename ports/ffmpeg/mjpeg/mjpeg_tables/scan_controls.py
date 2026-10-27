"""Relink the original decoder after changing marker classification or stuffed output."""
import argparse
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mjpeg.mjpeg_tables.controls import difference, pixels, variant
from mjpeg.mjpeg_tables.scan_check import cases, inspect

EDITS = {"marker": ("scan.vive", "lt tag 192 -> search high", "lt tag 251 -> search high"),
         "stuffing": ("scan.vive", "bytes.store dst out 255 ?", "bytes.store dst out 254 ?")}
LS_EDITS = {"ls-stuffing": ("scan.vive", "or tag tag 0x7f80", "or tag tag 0x7f00"),
            "restart": ("segment.vive", "set interval value", "set interval 0")}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("product", "source", "core", "scan", "work"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--inputs", type=Path, nargs="+", required=True)
    p.add_argument("--movies", type=Path, nargs="+", required=True)
    p.add_argument("--cc", required=True)
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--local", action="store_true")
    p.add_argument("--jpeg-ls", action="store_true")
    a=p.parse_args()
    product, source, core, scan, work = [getattr(a,n).resolve() for n in ("product","source","core","scan","work")]
    rows = list(cases(product/"ffprobe",a.inputs))
    with gzip.open(scan/"vive.gz","rb") as f:
        reference = f.read()
    baseline = [pixels(product/"ffmpeg",film) for film in a.movies]
    assert all(status == 0 and data for status,data in baseline)
    results = {}
    for name, change in (LS_EDITS if a.jpeg_ls else EDITS).items():
        stage = work/name
        archive,obj = variant(product,source,core,stage,change,a.cc,a.sanitize,a.local)
        trace,_ = inspect(product,scan/"input.bin",rows,stage/"scan-client",a.sanitize,obj,archive)
        # The direct scan client does not call the DRI marker reader.
        assert (trace == reference) == (name == "restart")
        result = {}
        for film,(rc,original) in zip(a.movies,baseline):
            status,actual = pixels(stage/"ffmpeg",film)
            result[film.name] = dict(status=[rc,status], pixels=difference(original,actual))
        assert any(row["pixels"]["different_bytes"] for row in result.values())
        results[name] = dict(edit=list(change),trace=difference(reference,trace),movies=result)
    (work/"results.json").write_text(json.dumps(results,indent=2)+"\n")
    print(json.dumps(results))
