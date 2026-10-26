"""Compare a frozen checked x86 IDCT with the original f146 Linux stock-auto bytes."""
import argparse
import ctypes as ct
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[4]
JPEG = Path("ports/ffmpeg/mjpeg")
WORD = ct.c_uint64


def git(*args):
    return subprocess.check_output(["git", "-C", ROOT, *args])


def checked_decoder(work, revision, compiler, cc):
    paths = git("ls-tree", "-r", "--name-only", revision, "--", JPEG).decode().splitlines()
    for path in paths:
        if path.endswith(".vive"):
            (work/Path(path).name).write_bytes(git("show", f"{revision}:{path}"))
    generated = work/"decode.c"
    with generated.open("wb") as out:
        subprocess.run([compiler,"export",work/"mjpeg.vive","mjpeg_decode_x86","vive_mjpeg_decode"],
                       stdout=out,check=True)
    library = work/"decode.so"
    subprocess.run([cc,"-std=c11","-O2","-shared","-fPIC","-I",compiler.parents[3]/"runtime",
                    generated,"-o",library],check=True)
    decode = ct.CDLL(str(library)).vive_mjpeg_decode
    decode.argtypes = [ct.c_void_p,ct.c_size_t,ct.c_void_p,ct.c_size_t,ct.POINTER(WORD),ct.POINTER(WORD)]
    decode.restype = ct.c_bool
    return decode


def run(archive, decode):
    load = lambda path: json.loads(archive.read("receipts/"+path))
    frames = load("diagnostic-report.json")["frames"]
    calls = {c["case"]:c for c in load("diagnostic-native-calls.json") if c["kind"] == "metadata"}
    processes = load("diagnostic-processes.json")
    # The frozen checker's per-frame reference is forced simple followed
    # immediately by stock auto. Extra abbreviated-stream calibration runs
    # do not satisfy this pair and should not shift the frame alignment.
    autos = [i for i,p in enumerate(processes) if "-xerror" in p["argv"]
             and "-noautorotate" in p["argv"] and "-idct" not in p["argv"]
             and "-idct" in processes[i-1]["argv"]]
    assert len(frames) == len(autos) == 40
    rows = []
    for frame,i in zip(frames,autos):
        name = frame["name"]
        m = calls[name]
        packet = archive.read(f"diagnostic-evidence/native-calls/{m['number']:03d}-{name}-metadata/packet")
        reference = archive.read(f"diagnostic-evidence/process-{i:03d}/stdout")
        assert processes[i]["returncode"] == 0 and m["metadata"][3] == len(reference)
        out = (ct.c_uint8 * len(reference))()
        size,used = WORD(0),WORD(0)
        assert decode(packet,len(packet),out,len(reference),ct.byref(size),ct.byref(used)), name
        assert size.value == len(reference) and used.value == len(packet), name
        assert bytes(out) == reference, name
        rows.append({"name":name, "stock_process":i, "packet_bytes":len(packet),
                     "sample_precision":frame["sample_precision"], "samples":frame["stock_pixels"]["samples"],
                     "raw_bytes":len(reference), "different_samples":0})
    return load("summary.json"),rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--source-revision",required=True)
    p.add_argument("--native-c",type=Path,required=True)
    p.add_argument("--compiler-revision",required=True)
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("--report",type=Path,required=True)
    args = p.parse_args()
    revision = git("rev-parse","--verify",args.source_revision+"^{commit}").decode().strip()
    with tempfile.TemporaryDirectory() as tmp, zipfile.ZipFile(args.archive) as archive:
        decode = checked_decoder(Path(tmp),revision,args.native_c.resolve(),args.cc)
        origin,rows = run(archive,decode)
    report = {"kind":"Checked x86 arithmetic run locally against retained Linux stock-auto output",
              "local_machine":platform.machine(), "cc_target":subprocess.check_output(
                  [args.cc,"-dumpmachine"],text=True).strip(), "checked_source_revision":revision,
              "checked_entry":"mjpeg_decode_x86", "local_compiler_revision":args.compiler_revision,
              "local_native_c":os.path.relpath(args.native_c.resolve(),ROOT),
              "retained_source_revision":origin["source"], "retained_compiler_revision":origin["compiler_source"],
              "retained_stock_revision":origin["stock_source"], "cases":len(rows),
              "compared_samples":sum(row["samples"] for row in rows),
              "compared_bytes":sum(row["raw_bytes"] for row in rows), "different_samples":0, "frames":rows}
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    print(f"{report['cases']} frames, {report['compared_samples']} samples, {report['different_samples']} differences")


if __name__ == "__main__":
    main()
