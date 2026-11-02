"""Reissue the original AAC configuration and four registered LATM writer C exports."""
import argparse
import ctypes
import fcntl
import importlib.util
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
FFMPEG = HERE.parent / "ffmpeg"
C76 = "c76fe1936fa62cfc2afb73cec57b3ce470f4cc57"
E216 = "e216a76f8f15e6d92c15d1946a3ca28f174631e1"
AAC = "bfd9dcd36e82f8084b40f4cf7fbd1881afe9c2db"
LATM = "45490a54687bf71f20c205206c02a8f1303aa4a6"


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def issuer(args, revision):
    provided = args.c76_core if revision == C76 else args.e216_core
    if provided:
        return provided.resolve()
    args.cache.mkdir(parents=True, exist_ok=True)
    with (args.cache / (revision + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if revision == C76:
            core = args.cache / "sources/h264-external-compiler/core"
            if not core.is_dir():
                subprocess.run([sys.executable, FFMPEG / "packet_products/build.py", "stage",
                                "h264-external-compiler", "--repo", args.repo, "--sources", args.cache / "sources"], stdout=sys.stderr, check=True)
        else:
            target = args.cache / revision
            core = target / "core"
            if not (target / "revision").is_file():
                with tempfile.TemporaryDirectory(dir=args.cache) as tmp:
                    staged = Path(tmp) / "stage"
                    subprocess.run([sys.executable, FFMPEG / "authoring/release_source/srt/stage.py",
                                    "--repo", args.repo, "--output", staged], stdout=sys.stderr, check=True)
                    staged.rename(target)
        if not (core / ".lake/build/bin/nativeC").is_file():
            subprocess.run([args.lake, "build", "nativeC"], cwd=core, stdout=sys.stderr, check=True)
    return core


def aac_checks(lib):
    byte = ctypes.c_uint8
    word = ctypes.c_uint64
    fn = lib.vive_m4a_config
    fn.argtypes = [ctypes.POINTER(byte), ctypes.c_size_t, ctypes.POINTER(byte), ctypes.c_size_t,
                   word, word, word, word, ctypes.POINTER(byte), ctypes.c_size_t, *([ctypes.POINTER(word)] * 4)]
    fn.restype = ctypes.c_bool
    audio = (byte * 66)(0x12, 0x10)
    channels = (byte * 16)(0, 1, 2, 3, 4, 5, 6, 8)
    fields = (byte * 44)()
    results = [word() for _ in range(4)]
    values = [ctypes.byref(value) for value in results]
    if not fn(audio, len(audio), channels, len(channels), 0, 16, 528, 0, fields, len(fields), *values):
        raise ValueError("AAC-LC stereo configuration was refused")
    actual = struct.unpack_from("<4I", bytes(fields))
    if actual != (2, 4, 44100, 2) or results[2].value != 0:
        raise ValueError(f"unexpected decoded AAC-LC fields {actual}")
    if fn(audio, len(audio), channels, len(channels), 0, 16, 528, 0, fields, 3, *values):
        raise ValueError("AAC output accepted an undersized field buffer")
    return {"object_type": actual[0], "sampling_index": actual[1], "rate": actual[2],
            "channel_config": actual[3], "undersized_fields_refused": True}


def latm_checks(lib):
    byte = ctypes.c_uint8
    word = ctypes.c_uint64
    fn = lib.vive_latm_input
    fn.argtypes = [ctypes.POINTER(byte), ctypes.c_size_t, word, word, ctypes.POINTER(word)]
    fn.restype = ctypes.c_bool
    cases = [(b"\x00", 1, 0, 0), (b"\x00", 0, 1, 2), (b"\x00", 0, 0, 1), (b"\x56\xe0\x01\x00", 0, 0, 0)]
    result = []
    for packet, passthrough, configured, expected in cases:
        data = (byte * len(packet)).from_buffer_copy(packet)
        action = word()
        if not fn(data, len(data), passthrough, configured, ctypes.byref(action)) or action.value != expected:
            raise ValueError("LATM packet action differs from the original schedule")
        result.append(action.value)
    return {"passthrough_configured_setup_and_loas": result}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study", choices=("aac", "latm"))
    p.add_argument("--repo", type=Path, default=REPO)
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_AUTHORING_CACHE", "/tmp/vive-authoring-history")))
    p.add_argument("--c76-core", type=Path)
    p.add_argument("--e216-core", type=Path)
    p.add_argument("--lake", default="lake")
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--raw-dir", type=Path)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    aac = args.study == "aac"
    tree = HERE / "sources" / ("aac-config" if aac else "latm")
    folder = tree / ("ports/ffmpeg/aac/config" if aac else "ports/ffmpeg/latm")
    sys.path.insert(0, str(HERE / "sources/packet-build"))
    original = module("original_packet_build", folder / "build.py")
    os.environ["VIVE_STDLIB"] = str(tree / "core/std")
    rows = []
    with tempfile.TemporaryDirectory(prefix="vive-packet-export-") as tmp:
        for revision in ((C76, E216) if aac else (E216,)):
            core = issuer(args, revision)
            dest = Path(tmp) / revision
            archive = original.library(dest, core / ".lake/build/bin/nativeC", args.cc, core / "runtime")
            units = sorted(dest.glob("vive_*.c"))
            library = dest / "qualified.so"
            subprocess.run([args.cc, "-shared", *sorted(dest.glob("*.o")), "-o", library], check=True)
            checks = (aac_checks if aac else latm_checks)(ctypes.CDLL(str(library)))
            row = {"issuer": revision, "generated_c_bytes": sum(unit.stat().st_size for unit in units),
                   "units": {unit.name: unit.stat().st_size for unit in units}, "checks": checks,
                   "static_archive_bytes": archive.stat().st_size}
            if not aac:
                row.update(source_bytes=(folder / "mux.vive").stat().st_size,
                           native_adapter_bytes=(folder / "latm_vive.h").stat().st_size)
            rows.append(row)
            if args.raw_dir:
                shutil.copytree(dest, args.raw_dir / revision, dirs_exist_ok=True)
    expected = {"generated_c_bytes": 21885, "static_archive_bytes": 9216} if aac else {"source_bytes": 5138, "native_adapter_bytes": 3393,
                                                          "generated_c_bytes": 30386, "static_archive_bytes": 14082}
    text = json.dumps({"source_revision": AAC if aac else LATM, "original": expected, "rows": rows}, indent=2) + "\n"
    if args.out:
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
