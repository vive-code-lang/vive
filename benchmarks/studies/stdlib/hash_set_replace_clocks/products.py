"""Issue the measured replacement library and link the two original placements."""
from pathlib import Path
import fcntl
import gzip
import json
import subprocess
import tempfile

from benchmarks.studies.stdlib.byte_suffix.run import issuer

HERE = Path(__file__).resolve().parent
KINDS = ("replace_word", "replace_owner")
LAYOUTS = ("clock-first", "kernel-first")
CFLAGS = ("-O3", "-march=x86-64-v3", "-std=c11")
with gzip.open(HERE / "sources.json.gz", "rt") as stream:
    SOURCE = json.load(stream)


def run(*command, **options):
    subprocess.run(command, check=True, **options)


def prepare_role(args, role, edition, *, input_reserve=False):
    source = SOURCE["roles"][edition]
    product_name = role + "-input-reserve" if input_reserve else role
    dest = args.cache / "products" / source["source"] / product_name
    dest.parent.mkdir(parents=True, exist_ok=True)
    with (dest.parent / (product_name + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if (dest / "build.json").is_file():
            return dest
        with tempfile.TemporaryDirectory(dir=dest.parent) as temporary:
            tmp = Path(temporary)
            tree = tmp / "source"
            for path, blob in source["graph"].items():
                target = tree / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(SOURCE["blobs"][blob])
            if input_reserve:
                if role == "rust":
                    client = tree / SOURCE["rust"]
                    client.write_text(client.read_text().replace("if mode == 6 {", "if mode == 6 || mode == 0 {"))
                else:
                    client = tree / SOURCE["workload"]
                    select = "  select.eq cap mode 6 n cap\n"
                    client.write_text(client.read_text().replace(select, select + "  select.eq cap mode 0 n cap\n"))
            products = tmp / "linked"
            products.mkdir()
            driver = tree / SOURCE["driver"]
            if role == "rust":
                body = products / "rust.a"
                run(args.rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
                    "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort", tree / SOURCE["rust"], "-o", body)
            elif role == "cpp":
                body = products / "cpp.o"
                run(args.cxx, "-O3", "-march=x86-64-v3", "-std=c++17", "-c", HERE / "control.cpp", "-o", body)
            else:
                provided = args.issuers / source["issuer"] / "core" if args.issuers else None
                core = issuer(args.repo, args.cache, source["issuer"], provided, args.lake)
            for kind in KINDS:
                symbol = ("run_" if role in ("rust", "cpp") else "vive_") + kind
                if role not in ("rust", "cpp"):
                    c = products / (kind + ".c")
                    body = products / (kind + ".o")
                    with c.open("wb") as output:
                        run(core / ".lake/build/bin/nativeC", "export", tree / SOURCE["workload"], kind, symbol, stdout=output)
                    run(args.cc, *CFLAGS, "-I", core / "runtime", "-DVIVE_OBSERVE=0", "-c", c, "-o", body)
                clock = products / (kind + "-driver.o")
                run(args.cc, *CFLAGS, "-DKERNEL=" + symbol, "-c", driver, "-o", clock)
                for layout, objects in zip(LAYOUTS, ((clock, body), (body, clock))):
                    run(args.cxx if role == "cpp" else args.cc, "-Wl,-u," + symbol, *objects,
                        "-pthread", "-lm", "-ldl", "-o", products / (kind + "-" + role + "-" + layout))
            (products / "build.json").write_text(json.dumps({"role": role, "source": source["source"],
                "measured_source": source.get("measured_source", source["source"]), "issuer": source["issuer"], "build_only_reserve": "input size" if input_reserve else "original"}, indent=2) + "\n")
            products.rename(dest)
    return dest
