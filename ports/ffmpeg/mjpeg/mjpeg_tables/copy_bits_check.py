"""Apply the native ff_copy_bits companion in an isolated stock build and exercise borrowed spans."""
import argparse
import json
from pathlib import Path
import resource
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.rational.build import recipe
from mjpeg.mjpeg_tables.restart_check import fixture, call
from upstream.avclient import client_link


def bit_client(product, out, extra=None):
    link = client_link(product)
    link[link.index("ffprobe_g")] = str(out)
    link[1:1] = ["-I.", "-Isrc", str(HERE/"copy_bits_guard.c")]
    if extra:
        link.insert(link.index("-lavcodec"), str(extra))
    subprocess.run(link, cwd=product, check=True)
    return out


def apply(product, work):
    source = "src/libavcodec/bitstream.c"
    objname = "libavcodec/bitstream.o"
    overlay = work/"upstream"
    changed = overlay/"libavcodec/bitstream.c"
    changed.parent.mkdir(parents=True)
    shutil.copy2(product/source, changed)
    subprocess.run(["patch", "--batch", "-p1", "-i", HERE.parents[1]/"upstream/mjpeg-copy-bits-tail.patch"],
                   cwd=overlay, check=True)
    args = recipe(product, source, objname, " -o " + objname + " ")
    args[args.index(source)] = str(changed)
    args.insert(1, "-Isrc/libavcodec")
    obj = work/"bitstream.o"
    for flag, dest in (("-o",obj), ("-MF",obj.with_suffix(".d")), ("-MT",obj)):
        args[args.index(flag)+1] = str(dest)
    subprocess.run(args,cwd=product,check=True)
    return obj


def fixed_product(stock, work, extra, samples):
    product = work/"corrected"
    # A private tree preserves the frozen stock binaries and original reports.
    shutil.copytree(stock, product, symlinks=True,
                    ignore=lambda folder,names: ["data"] if Path(folder)==stock/"tests" else [])
    shutil.copy2(extra, product/"libavcodec/bitstream.o")
    targets = sorted(p.stem for p in (stock/"tests/data/fate").glob("*.rep"))
    assert targets
    subprocess.run(["make","-j1","ffmpeg","ffprobe"],cwd=product,check=True)
    subprocess.run(["make","-j1","SAMPLES="+str(samples),*("fate-"+t for t in targets)],
                   cwd=product,check=True)
    reports = list((product/"tests/data/fate").glob("*.rep"))
    assert len(reports) == len(targets) and all(b":0:" in p.read_bytes() for p in reports)
    return product, targets


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "work", "restart", "samples"):
        p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--sanitize",action="store_true")
    a = p.parse_args()
    stock, w = a.stock.resolve(), a.work.resolve()
    w.mkdir(parents=True)
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    obj = apply(stock,w)
    results = {}
    if not a.sanitize:
        native = bit_client(stock,w/"native")
        results["original"] = subprocess.check_output([native,"original"],text=True).strip()
    corrected = bit_client(stock,w/"fixed",obj)
    results["fixed"] = subprocess.check_output([corrected,"fixed"],text=True).strip()
    actual_reader = fixture(stock,w/"readers",a.sanitize,obj)
    rows = []
    for row in json.loads(a.restart.read_text()):
        if row["kind"] != "scan":
            continue
        data = w/"input"
        data.write_bytes(bytes.fromhex(row["input"]))
        guarded = call(actual_reader,"scan","guard",data)
        native = bytes.fromhex(row["stock_padded"])
        assert guarded==(0,native), (row["case"],guarded)
        rows.append(dict(case=row["case"],original_guard_status=row["stock_guard_status"],
                         corrected_status=guarded[0],bytes=guarded[1].hex()))
    results["scans"] = rows
    product, reports = fixed_product(stock,w,obj,a.samples.resolve())
    results["reports"] = reports
    results["corrected"] = str(product)
    (w/"results.json").write_text(json.dumps(results,indent=2)+"\n")
    print(results["fixed"],"guarded bit copies;",len(rows),"original scan inputs;",len(reports),"FATE reports")
