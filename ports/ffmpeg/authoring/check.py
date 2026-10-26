"""Grade the packet-conversion authoring pilot against pinned FFmpeg."""

import argparse
import ctypes as ct
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

import tiktoken

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from fixtures import execute, verify_reference
from reference import REVISION, ROOT

ENTRIES = (("decode_s24be", "s24be", "s32le", 3, 4), ("encode_s24be", "s32le", "s24be", 4, 3))


def corpus(reference, cli):
    rng = random.Random(239)
    edges = [0, 1, 0xffffff, 0xfffffe, 0x7fffff, 0x800000, 0x800001, 0x010203, 0x008000, 0xff7fff]
    for entry, before, after, width, out_width in ENTRIES:
        for channels in (1, 2):
            for frames in (0, 1, 17, 257, 65536):
                count = frames * channels
                samples = (edges + [rng.randrange(1 << 24) for _ in range(max(0, count - len(edges)))])[:count]
                if width == 3:
                    data = b"".join(s.to_bytes(3, "big") for s in samples)
                else:
                    data = b"".join((s * 256 + rng.randrange(256)).to_bytes(4, "little") for s in samples)
                expected = execute([reference, "-hide_banner", "-v", "error", "-f", before, "-ar", "48000",
                                    "-ac", str(channels), "-i", "pipe:0", "-c:a", "pcm_" + after,
                                    "-f", after, "pipe:1"], data) if frames else b""
                assert len(expected) == out_width * count
                if cli:
                    cmd = [cli, "-f", before, "-ar", "48000", "-ac", str(channels), "-i", "-", "-f", after, "-"]
                    assert execute(cmd, data) == expected
                    if frames == 1:
                        bad = subprocess.run(cmd, input=data + b"\x77", capture_output=True)
                        assert bad.returncode == 1 and not bad.stdout
                yield entry, data, expected


def compile_candidate(source, compiler, cc, tmp, *, entries=ENTRIES):
    cc_sources = []
    if source.suffix == ".vive":
        for name, *_ in entries:
            p = subprocess.run([compiler, "export", source, name, "vive_" + name], capture_output=True)
            if p.returncode:
                return None, p.stderr.decode().replace(str(source), source.name).strip()
            output = tmp / (name + ".c")
            output.write_bytes(p.stdout)
            cc_sources.append(output)
    else:
        cc_sources.append(source)
    library = tmp / (source.suffix[1:] + ".so")
    p = subprocess.run([cc, "-O3", "-std=c11", "-shared", "-fPIC", "-I", ROOT / "core/runtime",
                        *cc_sources, "-o", library], capture_output=True)
    if p.returncode:
        return None, p.stderr.decode().replace(str(source), source.name).strip()
    return ct.CDLL(str(library)), None


def check_call(fn, data, expected, capacity, offset):
    # Give the destination a tail even at exact capacity to observe overwrites.
    guard = b"\xa5" * (capacity + offset + 3)
    input_guard = b"\x9b" * offset + data + b"\x9b\x9b"
    src = ct.create_string_buffer(input_guard, len(input_guard))
    dst = ct.create_string_buffer(guard, len(guard))
    count = ct.c_uint64(0xcafe1234)
    success = fn(ct.byref(src, offset), len(data), ct.byref(dst, offset), capacity, ct.byref(count))
    good = expected is not None
    if success != good or count.value != (len(expected) if good else 0xcafe1234):
        return "wrong status or result length"
    want = guard if not good else guard[:offset] + expected + guard[offset + len(expected):]
    if src.raw != input_guard or dst.raw != want:
        return "wrong PCM bytes or modified guard/input"
    return None


def grade(source, compiler, cc, tmp, vectors):
    text = source.read_text()
    result = {"source": source.name, "bytes": len(text.encode()), **{name: len(tiktoken.get_encoding(name).encode(
        text, disallowed_special=())) for name in ("o200k_base", "cl100k_base")}}
    library, diagnostic = compile_candidate(source, compiler, cc, tmp)
    result["build"] = diagnostic or "pass"
    if library is None:
        return result
    functions = {}
    for entry, *_ in ENTRIES:
        fn = getattr(library, "vive_" + entry)
        fn.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_size_t, ct.POINTER(ct.c_uint64)]
        fn.restype = ct.c_bool
        functions[entry] = fn
    trials = {"accepted": 0, "short_output": 0, "partial_input": 0}
    for entry, data, expected in vectors:
        cases = [("accepted", data, expected, len(expected)), ("accepted", data, expected, len(expected) + 7)]
        if expected:
            cases.append(("short_output", data, None, len(expected) - 1))
        cases.append(("partial_input", data + b"\x77", None, len(expected) + 8))
        for category, src, out, cap in cases:
            for offset in (0, 1, 3):
                problem = check_call(functions[entry], src, out, cap, offset)
                if problem:
                    return {**result, "first_failure": {"entry": entry, "category": category, "bytes": len(src),
                                                      "capacity": cap, "offset": offset, "reason": problem}}
                trials[category] += 1
    return {**result, "trials_passed": trials}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reference", required=True, type=Path)
    p.add_argument("--native-c", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    p.add_argument("--compiler-revision", help="the Git revision used to build the supplied Core compiler")
    p.add_argument("--cli", type=Path, help="also run the standalone stdin-to-stdout conversions")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--report", type=Path)
    p.add_argument("sources", nargs="+", type=Path)
    args = p.parse_args()
    ref = args.reference.resolve()
    verify_reference(ref)
    vectors = list(corpus(ref, args.cli.resolve() if args.cli else None))
    with tempfile.TemporaryDirectory(prefix="vive-pcm-authoring-") as temp:
        candidates = []
        for i, source in enumerate(args.sources):
            tmp = Path(temp) / str(i)
            tmp.mkdir()
            candidates.append(grade(source.resolve(), args.native_c.resolve(), args.cc, tmp, vectors))
    report = {"ffmpeg_revision": REVISION, "core_revision": args.compiler_revision, "tiktoken": tiktoken.__version__,
              "cc": execute([args.cc, "--version"]).decode().splitlines()[0],
              "stock_vectors": len(vectors), "standalone_cli_checked": bool(args.cli), "candidates": candidates}
    output = json.dumps(report, indent=2) + "\n"
    if args.report:
        args.report.write_text(output)
    print(output, end="")
