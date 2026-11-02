"""Profile the same checked, C++ and Rust collection bodies as the elapsed clock."""
import subprocess

from engine import digest
from benchmarks.toolchain_sources import public_bytes
from benchmarks.studies.core.optimizer.instructions import guest_instructions


def instructions(family, cases, arms, products, language, output, cpu, valgrind, calls):
    """Count complete lifetimes inside the linked public export."""
    output.mkdir(parents=True, exist_ok=True)
    rows = []
    for kind, size, mode, layout in cases:
        for arm in arms:
            symbol = ("vive_" if language(kind, arm) == "vive" else "run_") + kind
            trace = output / f"{kind}-{size}-{mode}-{layout}-{arm}.callgrind"
            program = products(kind, arm, layout)
            command = ["taskset", "-c", str(cpu), valgrind, "--quiet", "--tool=callgrind",
                       "--collect-atstart=no", "--toggle-collect=" + symbol,
                       "--callgrind-out-file=" + str(trace), str(program), str(size), str(mode), str(calls)]
            result = subprocess.run(command, check=True, text=True, capture_output=True)
            value, _ = map(int, result.stdout.split())
            count = guest_instructions(trace)
            if value != (digest(family)(kind, size, mode) * calls & ((1 << 64) - 1)) or count == 0:
                raise ValueError(f"{program} failed its output or marked export check")
            rows.append({"case": [kind, size, mode, layout], "arm": arm, "symbol": symbol,
                         "instructions": count, "calls": calls, "instructions_per_lifetime": count / calls,
                         "checksum": value, "argv": command, "profile": str(trace)})
    return {"unit": "guest instructions inside the linked collection export", "profiles": rows}



def heap(family, cases, arms, links, repo, output, cpu, args):
    """Relink the held object with Vive's untimed glibc allocation observer."""
    source = output / "observer"
    source.mkdir(parents=True, exist_ok=True)
    revision = "5b33a3790720247261598a4805085bb7278a0b1b"
    files = ("alloc_audit.c", "alloc_audit.h", "heap_ledger.h")
    requests = {name: (revision, "core/bench/owned-vector/" + name) for name in files}
    for name, body in public_bytes(repo, requests).items():
        (source / name).write_bytes(body)
    observer = source / "heap.o"
    subprocess.run([args.cc, "-std=c11", "-O3", "-march=x86-64-v3", "-DOWNED_AUDIT_HEAP",
                    "-c", source / "alloc_audit.c", "-o", observer], check=True)
    programs = {}
    for (kind, arm), (actor, language) in links.items():
        unit = actor / kind
        object_name = {"vive": kind + ".o", "cpp": "cpp.o", "rust": "rust.a"}[language]
        linker = args.cxx if language == "cpp" else args.cc
        program = output / f"{kind}-{arm}-heap"
        subprocess.run([linker, unit / f"{kind}-{language}-audit-driver.o", observer,
                        unit / object_name, "-pthread", "-lm", "-ldl", "-o", program], check=True)
        programs[kind, arm] = program
    fields = ("malloc", "calloc", "initial_realloc", "frees", "resizes", "sixteen_byte_requests",
              "requested_bytes", "peak_requested_bytes", "final_requested_bytes", "final_usable_bytes")
    rows = []
    for kind, size, mode in dict.fromkeys((kind, size, mode) for kind, size, mode, _ in cases):
        for arm in arms:
            command = ["taskset", "-c", str(cpu), str(programs[kind, arm]), str(size), str(mode), str(args.calls)]
            result = subprocess.run(command, text=True, capture_output=True, check=True)
            value, _ = map(int, result.stdout.split())
            counts = dict(zip(fields, map(int, result.stderr.split()), strict=True))
            if value != (digest(family)(kind, size, mode) * args.calls & ((1 << 64) - 1)):
                raise ValueError(f"{command} returned the wrong collection history")
            rows.append({"case": [kind, size, mode], "arm": arm, "calls": args.calls, "checksum": value,
                         "counts": counts, "argv": command})
    return {"scope": "complete collection lifetime in an untimed glibc allocation driver",
            "observer_revision": revision, "profiles": rows}
