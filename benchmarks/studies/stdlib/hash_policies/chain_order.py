"""Measure key comparisons before and after the dense directory relinks its chains."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import re
import shutil
import subprocess
import time

from .products import FLAGS, MODES, build_lock, compiler, stage_program

COUNTERS = """#include <stdio.h>
static unsigned phase;
static unsigned long long visits[3];
__attribute__((destructor)) static void report_visits(void) {
    fprintf(stderr, "key comparisons %llu %llu %llu\\n", visits[0], visits[1], visits[2]);
}
"""
EQUAL = """struct CountEqual {
    bool operator()(Word left, Word right) const noexcept {
        ++visits[phase];
        return left == right;
    }
};

"""


def checked_counter(source):
    # The pinned emitter calls the word comparison once for each live policy cell.
    candidate = r"(?m)^(L\d+: )(if \(vv_p_\d+\(&s14, &\(\*a1\), &s15\)\) goto L15; goto L15;)$"
    marked, visits = re.subn(candidate, r"\1++visits[phase]; \2", source)
    reserve = r"(?m)^(L\d+: )(s\d+ = a1 \+ UINT64_C\(37\); .*\nL\d+: .*\n)(L\d+: )"
    marked, phases = re.subn(reserve, r"\1phase = 1; \2\3phase = 2; ", marked)
    if visits != 1 or phases != 1:
        raise ValueError("could not locate the pinned policy_find comparison and final reserve")
    return COUNTERS + marked


def unchecked_find(source):
    # Restrict this finite valid-input control to the two guards in policy_find.
    position = source.index("(&s14, &(*a1), &s15)) goto L15; goto L15;")
    start = source.rindex("static inline int ", 0, position)
    stop = source.index("\n}", position)
    body = source[start:stop]
    guards = ("if (!((*a3) < (*s7).len)) goto L31; ",
              "if (!(vv_slots_has(&(*s6), (*a4)))) goto L31; ")
    for guard in guards:
        if body.count(guard) != 1:
            raise ValueError("could not locate the pinned policy_find traversal guard")
        body = body.replace(guard, "")
    return source[:start] + body + source[stop:]


def cpp_counter(source):
    source = source.replace("template<bool Collide>\nstruct Hasher", EQUAL + "template<bool Collide>\nstruct Hasher")
    source = source.replace("Hasher<Collide>> map", "Hasher<Collide>, CountEqual> map")
    source = source.replace("Hasher<Collide>> set", "Hasher<Collide>, CountEqual> set")
    for table in ("map", "set"):
        reserve = f"{table}.reserve({table}.size() + n + 37);"
        source = source.replace(reserve, "phase = 1; " + reserve + " phase = 2;")
    return COUNTERS + source


def build(args, modes):
    with build_lock(args.cache):
        core = compiler(args, "after")
        source = stage_program(args.repo, args.cache, "unification", unified=True)
    directory = args.work / "chain-products"
    directory.mkdir(exist_ok=True)
    products = {}
    designs = (("preserve", False, False), ("relink", False, True),
               ("prepend", True, False), ("prepend_relink", True, True))
    for arm, prepend, relink in designs:
        words = source / "words.vive"
        if prepend or relink:
            edited = args.work / arm
            shutil.copytree(source.parents[2], edited, dirs_exist_ok=True)
            policy = edited / "core/std/hash_policy.vive"
            body = policy.read_text()
            if relink:
                start = body.index("reverse_chain:\n")
                stop = body.index("consume:\n", start)
                body = (body[:start] + "reverse_chain:\n  owner.load reverse meta bucket else broken\n"
                        "  jump consume\n" + body[stop:])
            if prepend:
                link_head = "  and pred hash mask\n  owner.load follow meta pred else broken\n"
                body = body.replace(link_head + "extend:\n", "extend:\n", 1)
                body = body.replace("put:\n  owner.store meta at follow",
                                    "put:\n" + link_head + "  owner.store meta at follow", 1)
            policy.write_text(body)
            words = edited / "core/bench/hash-bound/words.vive"
        for mode in modes:
            checked = subprocess.check_output([core / ".lake/build/bin/nativeC", "export", words,
                                               mode, "vive_history"], text=True)
            variants = {arm: checked}
            if arm in ("preserve", "prepend_relink"):
                variants[arm + "_without_traversal_checks"] = unchecked_find(checked)
            for variant, unit_source in variants.items():
                for counted in (False, True):
                    stem = f"{mode}-{variant}" + ("-visits" if counted else "")
                    program, unit = directory / stem, directory / (stem + ".c")
                    unit.write_text(checked_counter(unit_source) if counted else unit_source)
                    subprocess.run([args.cc, *FLAGS, "-std=c11", "-DPROFILE", "-I", core / "runtime",
                                    unit, source / "history.c", core / "runtime/runtime.c", "-o", program], check=True)
                    products[mode, variant, counted] = program
    cpp = source / "stock.cpp"
    counted_cpp = directory / "stock-visits.cpp"
    counted_cpp.write_text(cpp_counter(cpp.read_text()))
    for arm, macros in (("std", []), ("boost_flat", ["-DVIVE_BENCH_BOOST_FLAT"])):
        for counted, unit in ((False, cpp), (True, counted_cpp)):
            suffix = arm + ("-visits" if counted else "")
            obj = directory / (suffix + ".o")
            subprocess.run([args.cxx, *FLAGS, "-std=c++20", *macros, "-c", unit, "-o", obj], check=True)
            for mode in modes:
                program = directory / f"{mode}-{suffix}"
                subprocess.run([args.cc, *FLAGS, "-std=c11", "-DPROFILE", "-DSTOCK_MODE=" + str(MODES.index(mode)),
                                source / "history.c", obj, "-lstdc++", "-o", program], check=True)
                products[mode, arm, counted] = program
    return products


def diagnose(args):
    from .run import ORIGINAL, functional, observe

    start = time.monotonic()
    rows = ORIGINAL["clang"]["rows"]
    if not args.full:
        rows = [row for row in rows if row["case"] == "constant_set" and row["reserve"] == 1]
    modes = MODES if args.functional else sorted({row["case"] for row in rows})
    products = build(args, modes)
    grades = functional({(mode, arm): exe for (mode, arm, counted), exe in products.items() if not counted}) if args.functional else 0

    def compare(job):
        row, arm = job
        mode = row["case"]
        sample = observe(args, "unification", row, arm, products[mode, arm, False])
        tape = " ".join(str(row[k]) for k in ("n", "seed", "capacity", "reserve")) + "\n"
        result = subprocess.run([products[mode, arm, True]], input=tape, text=True, capture_output=True, check=True)
        if result.stdout != str(row["digest"]) + "\n":
            raise ValueError(f"{mode} {arm}: comparison observer returned the wrong digest")
        counts = re.fullmatch(r"key comparisons (\d+) (\d+) (\d+)\n", result.stderr)
        sample["key_comparisons"] = dict(zip(("fill", "reserve", "lookup_and_extract"), map(int, counts.groups())))
        return sample

    arms = ("preserve", "relink", "prepend", "prepend_relink", "preserve_without_traversal_checks",
            "prepend_relink_without_traversal_checks", "std", "boost_flat")
    jobs = [(row, arm) for row in rows for arm in arms]
    with ThreadPoolExecutor(args.jobs) as pool:
        samples = list(pool.map(compare, jobs))
    out = args.work / "chain-order.json"
    out.write_text(json.dumps({"functional_outputs": grades, "elapsed_seconds": time.monotonic() - start, "rows": samples}, indent=2) + "\n")
    print(f"{len(samples)} matched counter and ordinary histories, {grades} functional outputs")
    print(out)
