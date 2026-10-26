"""Compare the local and shared bit reversals through real registered FFmpeg codecs."""
import argparse
import ctypes as ct
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from pcm.special import check as special
from pcm.s302m import check as aes3
from reference import REVISION

BASE = "758fb299002dcd6120154f520bf48bd32abaace2"
BIT_MODULE = ROOT / "core/std/bit_reverse.vive"


def words(core, tmp, cc):
    source = tmp / "words.vive"
    source.write_text("import storage\nimport " + os.path.relpath(BIT_MODULE, tmp.resolve()) + "\n" + "".join(
        f"\nproc reverse{n} in x:word out?:word ok = out err =\n"
        f"  call bits_reverse{n} x else bad\n  set out x\n  return ok\nbad:\n  return err\nend\n" for n in (8, 16)))
    entries = [(f"reverse{n}", f"vive_check_reverse{n}") for n in (8, 16)]
    subprocess.run([core / ".lake/build/bin/nativeC", "export-many", source, tmp,
                    *(s for pair in entries for s in pair)], cwd=core, check=True)
    library = tmp / "words.so"
    subprocess.run([cc, "-dynamiclib" if sys.platform == "darwin" else "-shared", "-std=c11", "-O3", "-fPIC",
                    "-I", core / "runtime", *(tmp / (symbol + ".c") for _, symbol in entries), "-o", library], check=True)
    native, word, cases = ct.CDLL(str(library)), ct.c_uint64, 0
    prefixes = (0, 0xc003000000000000)
    for width in (8, 16):
        fn = getattr(native, f"vive_check_reverse{width}")
        fn.restype, fn.argtypes = ct.c_bool, (word, ct.POINTER(word))
        for low in range(65536):
            expected = int(f"{low & ((1 << width) - 1):0{width}b}"[::-1], 2)
            for high in prefixes:
                out = word()
                assert fn(high | low, ct.byref(out)) and out.value == expected, (width, high, low)
                cases += 1
    return {"widths": [8, 16], "low16_values": 65536, "high_prefixes": [hex(x) for x in prefixes], "cases": cases}


def run(a):
    import tiktoken
    core, cc = a.core.resolve(), os.environ.get("CC", "cc")
    def tokens(source):
        return {n: len(tiktoken.get_encoding(n).encode(source.read_text())) for n in ("o200k_base", "cl100k_base")}
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d).resolve()
        result = {"original_producers": BASE, "compiler_and_runtime": a.compiler_revision, "ffmpeg": REVISION,
                  "system": platform.system(), "architecture": platform.machine(),
                  "cc": subprocess.check_output([cc, "--version"], text=True).splitlines()[0],
                  "avcodec_transport": "stdin, stdout and stderr pipes", "tokenizer_version": tiktoken.__version__,
                  "tokens": {"shared_module": tokens(BIT_MODULE)},
                  "words": words(core, tmp, cc), "emission": {}}
        fixed = tmp / "fixed"
        def original(path):
            dest = fixed / path.relative_to(ROOT)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(subprocess.check_output(["git", "show", BASE + ":" + str(path.relative_to(ROOT))], cwd=ROOT))
            return dest
        original(ROOT / "core/std/byte_layouts.vive")
        for label, family, file, archive in (("special", special, "samples.vive", "libvive_special_pcm.a"),
                                             ("s302m", aes3, "aes3.vive", "libvive_s302m.a")):
            src = HERE / label / file
            prev = original(src)
            result["tokens"][label] = {"original": tokens(prev), "shared": tokens(src)}
            old, new = fixed / label / "link", tmp / label / "link"
            for folder, source in ((old, prev), (new, src)):
                family.build.library(folder, core / ".lake/build/bin/nativeC", cc, core / "runtime", source)
            rows = {}
            for name in family.build.ENTRIES:
                out = "vive_" + name
                subprocess.run(["cmp", old / (out + ".o"), new / (out + ".o")], check=True)
                before, after = (p / (out + ".c") for p in (old, new))
                rows[name] = {"object_identical": True, "object_bytes": (new / (out + ".o")).stat().st_size,
                              "c_identical": before.read_bytes() == after.read_bytes(),
                              "c_bytes": [before.stat().st_size, after.stat().st_size]}
            result["emission"][label] = rows
            base = getattr(a, label).resolve()
            clients = [family.client(base / ff, new.parent / tag, None if ff == "stock" else new / archive)
                       for ff, tag in (("stock", "av-stock"), ("vive", "av-production"), ("hooks/vive", "av-hooks"))]
            if family is special:
                result[label] = {"registered": [special.suite(n, clients) for n in special.build.DECODERS],
                                 "spans": special.spans(new.parent, new.parent),
                                 "source_change": special.changed_samples(base, core, new.parent, clients[1])}
            else:
                result[label] = {"registered": aes3.domain(clients), "edges": aes3.packet_edges(clients),
                                 "burst_policy": aes3.policy(clients), "spans": aes3.spans(new.parent, new.parent),
                                 "source_change": aes3.changed(base, core, new.parent, clients[0])}
        a.out.write_text(json.dumps(result, indent=2) + "\n")
    print(f"Passed {result['words']['cases']} word cases and {sum(map(len, result['emission'].values()))} identical objects.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--core", type=Path, required=True)
    p.add_argument("--compiler-revision", required=True)
    p.add_argument("--special", type=Path, required=True)
    p.add_argument("--s302m", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    run(p.parse_args())
