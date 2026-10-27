"""Change a checked marker rule and compare the actual decoder's tables and pixels."""
import argparse
import json
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.rational.build import recipe
from bsf.annexb_build import library, SAN
from bsf.annexb_controls import edit, relink, source_tree
from mjpeg.mjpeg_tables.check import build

EDITS = {
    "quant": ("quant.vive", "bytes.write dst at u16le value ?", "bytes.write dst at u16le 1 ?"),
    "huffman": ("huffman.vive", "lt class 2 -> index invalid", "eq class 0 -> index invalid"),
    "padding": ("huffman.vive", "byte_fill values count tail 0 ?", "byte_fill values count tail 1 ?"),
    "length": ("segment.vive", "le length n -> accept done", "jump done"),
}


def pixels(ffmpeg, film):
    p = subprocess.run([ffmpeg, "-nostdin", "-v", "error", "-threads", "1", "-flags", "+bitexact",
                        "-idct", "simple", "-i", film, "-map", "0:v:0", "-fps_mode", "passthrough",
                        "-threads", "1", "-c:v", "rawvideo",
                        "-f", "rawvideo", "pipe:1"], capture_output=True, check=False)
    return p.returncode, p.stdout


def difference(first, second):
    common = min(len(first), len(second))
    changed = sum(a != b for a, b in zip(first, second))
    at = next((i for i, (a, b) in enumerate(zip(first, second)) if a != b), common)
    return dict(bytes=[len(first), len(second)], different_bytes=changed+abs(len(first)-len(second)),
                first_change=at if first != second else None)


def groups(source):
    spec = spec_from_file_location("jpeg_marker_build", source/"build.py")
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.GROUPS


def variant(product, source, core, stage, change, cc, sanitize, local):
    entries = groups(source)
    file, old, new = change
    altered = source_tree(stage, source, ("mjpeg_tables_adapter.h", "tables_vive.h", *entries))
    edit(altered/file, old, new)
    archive = library(altered, stage/"link", core, core/".lake/build/bin/nativeC", cc,
                      SAN if sanitize else (), local, entries, "tables_vive.h", "VIVE_MJPEG_TABLES_LOCAL")
    obj = None
    if local:
        obj = stage/"registered.o"
        target = "libavcodec/mjpegdec.o"
        flags = recipe(product, "src/libavcodec/mjpegdec.c", target, " -o "+target+" ")
        flags.insert(1, "-I"+str(stage/"link"))
        for opt, val in (("-o", obj), ("-MF", obj.with_suffix(".d")), ("-MT", obj)):
            flags[flags.index(opt)+1] = str(val)
        subprocess.run(flags, cwd=product, check=True)
    relink(product, None, archive, stage/"ffmpeg", obj, provider="mjpeg_tables")
    return archive, obj


def grade(product, source, core, work, film, markers, cc, sanitize, local, only=None):
    entries = groups(source)
    work.mkdir(parents=True)
    reference = pixels(product/"ffmpeg", film)
    assert reference[0] == 0 and reference[1]
    baseline = work/"markers"
    build(product, baseline, sanitize)
    raw = work/"original.raw"
    trace = subprocess.check_output([baseline, markers, raw])
    raw = raw.read_bytes()
    result = {}
    for name, (file, old, new) in EDITS.items():
        if file not in entries or (only and name != only):
            continue
        stage = work/name
        archive, obj = variant(product, source, core, stage, (file, old, new), cc, sanitize, local)
        status, decoded = pixels(stage/"ffmpeg", film)
        client = stage/"markers"
        build(product, client, sanitize, obj, archive)
        with TemporaryDirectory(dir=stage) as tmp:
            values = Path(tmp)/"values"
            actual = subprocess.check_output([client, markers, values])
            raw_delta = difference(raw, values.read_bytes())
        if name == "padding":
            assert (status, decoded) == reference and actual == trace and raw_delta["different_bytes"]
        else:
            assert actual != trace and (status, decoded) != reference
        result[name] = dict(edit=[old, new], status=[reference[0], status],
                            pixels=difference(reference[1], decoded), changed_semantic_trace=actual!=trace,
                            raw_table=raw_delta)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("product", "source", "core", "work", "film", "markers"):
        p.add_argument("--"+arg, type=Path, required=True)
    p.add_argument("--cc", required=True)
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--local", action="store_true")
    p.add_argument("--only", choices=EDITS)
    a = p.parse_args()
    result = grade(*(getattr(a, k).resolve() for k in ("product","source","core","work","film","markers")),
                   a.cc, a.sanitize, a.local, a.only)
    (a.work/"results.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result))
