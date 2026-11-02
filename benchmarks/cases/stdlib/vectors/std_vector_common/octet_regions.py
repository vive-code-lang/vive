"""Rebuild the measured owning-octet and packed-string receivers from Git."""
import os
from pathlib import Path
import platform
import shutil
import subprocess


PACKED_SEARCH = "525e9b8c39369e8ea8b300751206d561ecef13e0"
OCTET_SEARCH = "b6a4c8ce554ab6e5e55218ae7cf880765d88dd06"
PROTOTYPE_APPEND = "954e6dd4385406fb07db3731112440daedaed152"
PUBLIC_APPEND = "a669c13cd3f194e639160a49062ad2ca8da028de"
PACKED_APPEND = "a55998169726c63cc220059f92273c43d686d7f4"
OCTET_COLLECTIONS = "6292736c042c797303011d10f10179a680507ba6"
TEXT = Path("core/bench/utf8-mutate")
SUBJECTS = {
    "octet-append": [
        ("OctetText", PROTOTYPE_APPEND, Path("core/bench/owned-octets/measure.vive")),
        ("Utf8String-octets", PUBLIC_APPEND, TEXT / "measure.vive"),
        ("Utf8String-packed", PACKED_APPEND, TEXT / "measure.vive"),
    ],
    "octet-search": [
        ("Utf8String-packed", PACKED_SEARCH, TEXT / "search_region.vive"),
        ("Utf8String-octets", OCTET_SEARCH, TEXT / "search_region.vive"),
    ],
    "octet-collections": [
        ("vive", OCTET_COLLECTIONS, Path("core/bench/owned-octets/collections.vive")),
    ],
}


def git_source(root, revision, name):
    return subprocess.check_output(["git", "-C", root, "show", f"{revision}:{name}"], text=True)


def checked_sources(root, revision, entry, directory):
    pending, seen = [entry], set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        # Build.export selects the issuer's storage spelling in its entry file.
        lines = [line for line in git_source(root, revision, name).splitlines(keepends=True)
                 if line.strip() != "import storage"]
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("".join(lines))
        for line in lines:
            fields = line.split()
            if len(fields) == 2 and fields[0] == "import" and fields[1].endswith(".vive"):
                pending.append(Path(os.path.normpath(name.parent / fields[1])))
    return directory / entry


def executables(root, build, study):
    search = study == "octet-search"
    control_revision = OCTET_SEARCH if search else PROTOTYPE_APPEND
    driver = build.out / ("search_regions.rs" if search else "measure.rs")
    driver.write_text(git_source(root, control_revision, TEXT / driver.name))
    objects = [build.meter]
    libraries = []
    if search:
        cpp = build.out / "search_cpp.cc"
        cpp.write_text(git_source(root, OCTET_SEARCH, TEXT / cpp.name))
        objects.append(build.object(cpp, build.out / "search_cpp.o", cpp=True))
        libraries = ["-l", "c++" if platform.system() == "Darwin" else "stdc++"]
    proc, symbol = ("search_region", "vive_search") if search else ("measure_mutation", "vive_mutation")
    arms = {}
    for name, revision, source in SUBJECTS[study]:
        directory = build.out / name
        src = checked_sources(root, revision, source, directory)
        unit = build.export(src, proc, symbol)
        subprocess.run(["ar", "rcs", directory / "libmarked.a", unit, *objects], check=True)
        exe = directory / "client"
        subprocess.run([build.rust, "--edition=2021", "-Copt-level=3", *build.rust_target,
                        driver, "-L", directory, "-l", "static=marked", *libraries, "-o", exe], check=True)
        arms[name] = [exe, "vive"]
    arms["rust"] = [exe, "rust"]
    if search:
        arms["cpp"] = [exe, "cpp"]
    return arms


def collections(root, build):
    _, revision, entry = SUBJECTS["octet-collections"][0]
    directory = build.out / "collection"
    source = checked_sources(root, revision, entry, directory)
    unit = build.export(source, "collections", "vive_octet_collections")
    work = source.parent
    shutil.copyfile(unit.with_suffix(".c"), work / "unit.c")
    for name in [entry.parent / "collection_regions.rs", entry.parent / "collection_history.rs",
                 Path("core/bench/owned-collections/word_hash.rs")]:
        dst = directory / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(git_source(root, revision, name))
    rust = build.rust_archive(work / "collection_regions.rs", work / "stock.a", [])
    # Keep the retained C caller and its direct Callgrind requests in the same
    # translation unit as the Vive export. Bookkeeping goes outside the requests.
    driver = git_source(root, revision, entry.parent / "collection_region.c")
    request_header = "#include <valgrind/callgrind.h>"
    if not build.instructions:
        request_header = "#define CALLGRIND_START_INSTRUMENTATION ((void)0)\n#define CALLGRIND_STOP_INSTRUMENTATION ((void)0)"
    driver = driver.replace("#include <valgrind/callgrind.h>", request_header +
        "\nextern bool vive_region_begin(uint64_t);\nextern bool vive_region_end(uint64_t);")
    driver = driver.replace("    CALLGRIND_START_INSTRUMENTATION;", "    vive_region_begin(0);\n    CALLGRIND_START_INSTRUMENTATION;")
    driver = driver.replace("    CALLGRIND_STOP_INSTRUMENTATION;", "    CALLGRIND_STOP_INSTRUMENTATION;\n    vive_region_end(0);")
    caller = work / "caller.c"
    caller.write_text(driver)
    vive = build.link([build.object(caller, work / "vive.o", ["-DVIVE_OCTET_COLLECTION"]), build.meter], work / "vive")
    stock = build.link([build.object(caller, work / "rust.o"), rust, build.meter], work / "rust")
    for label, order, n, q in [("empty", 0, 0, 4), ("ascending-16", 0, 16, 32),
            ("ascending-256", 0, 256, 256), ("reverse-256", 1, 256, 256),
            ("permuted-256", 2, 256, 256), ("repeated-1024", 2, 1024, 512),
            ("eight-keys-4096", 3, 4096, 512)]:
        yield label, None, {"rust": [stock, order, n, q], "vive": [vive, order, n, q]}


def octet_cases(root, build, study):
    if study == "octet-collections":
        yield from collections(root, build)
        return
    arms = executables(root, build, study)
    n = 65536
    if study == "octet-append":
        for alignment, prefix, start, stop in [("aligned", 0, 0, n), ("shifted", 3, 1, n-1),
                                                ("opposite", 7, 2, n-3)]:
            for mode, capacity in [("reserved", n+prefix), ("grow", prefix)]:
                args = [n, capacity, prefix, start, stop, 0, 0]
                yield alignment+"-"+mode, None, {arm: [*cmd, *args] for arm, cmd in arms.items()}
        return
    for method, op in [("find", 0), ("rfind", 1), ("split-once", 3), ("split", 7)]:
        for shape, h, p in [("late", 3, 1), ("absent", 7, 4)]:
            args = [shape, n, 2, h, p, op]
            yield method+"-"+shape+"-pair", None, {arm: [*cmd, *args] for arm, cmd in arms.items()}
    for shape, m in [("periodic-hit", 1), ("overlap", 3)]:
        args = [shape, 8192, m, 3, 1, 7]
        yield "split-"+shape, None, {arm: [*cmd, *args] for arm, cmd in arms.items()}
