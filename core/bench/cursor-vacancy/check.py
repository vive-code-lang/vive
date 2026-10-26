"""Check cursor vacancy behavior and exact owner custody against an independent oracle."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
CORE = Path(os.getenv("VIVE_CORE", HERE.parents[1])).resolve()
BACKEND = Path(os.getenv("VIVE_NATIVE_C", CORE / ".lake/build/bin/nativeC")).resolve()
MASK = (1 << 64) - 1


def run(log, *argv, **kwargs):
    args = list(map(str, argv))
    record = dict(argv=args, cwd=str(Path(kwargs.get("cwd", Path.cwd())).resolve()),
                  exit=None, stdout="", stderr="")
    try:
        result = subprocess.run(args, capture_output=True, text=True, timeout=30, **kwargs)
        record.update(exit=result.returncode, stdout=result.stdout, stderr=result.stderr)
        assert result.returncode == 0, record
        return result.stdout
    except subprocess.TimeoutExpired as error:
        record.update(timeout=error.timeout,
                      stdout=error.stdout.decode(errors="replace") if isinstance(error.stdout, bytes) else error.stdout or "",
                      stderr=error.stderr.decode(errors="replace") if isinstance(error.stderr, bytes) else error.stderr or "")
        raise
    finally:
        with log.open("a") as stream:
            stream.write(json.dumps(record) + "\n")


def fold(h, word):
    return (h * 33 + word) & MASK


def expected(mode, seed, branch):
    """Model owning tokens and their release order with ordinary lists."""
    attempts, events = 0, []
    h = mode + 1

    def buffer():
        nonlocal attempts
        attempts += 1
        return []

    def owner(offset):
        nonlocal attempts
        token = (attempts, (seed + offset) & MASK)
        attempts += 1
        return token

    def release(token, observe=True):
        nonlocal h
        attempt, value = token
        events.append((attempt, 16, value))
        if observe:
            h = fold(fold(h, value), value ^ 90)

    if mode in (0, 1):
        source = buffer()
        source.extend(owner(i + 11) for i in range(4))
        extra = owner(99)
        if mode == 0:
            # Four reads and four keeps restore the original sequence. The
            # independent fifth owner has no vacancy and remains with us.
            release(extra)
            h = fold(h, 11)
        elif branch == 0:
            release(extra)
            h = fold(h, 21)
        else:
            release(source[1], observe=False)
            source[1] = extra
            h = fold(h, 22)
        for token in reversed(source):
            release(token)
    elif mode == 2:
        first = buffer()
        first.append(owner(11))
        second = buffer()
        second.append(owner(51))
        extra = owner(99)
        release(extra)
        h = fold(h, 31)
        for source in (first, second):
            for token in reversed(source):
                release(token)
    else:
        source = buffer()
        source.append(owner(11))
        extra = owner(99)
        release(extra)
        h = fold(h, 41)
        for token in reversed(source):
            release(token)
    return (1, h, attempts), events


def main(sanitize, output):
    output.mkdir(parents=True, exist_ok=True)
    commands = output / "commands.jsonl"
    commands.write_text("")
    # Preserve the fixture's relative import geometry, selecting the actual
    # library source from VIVE_CORE rather than the harness's checkout.
    staged = output / "source"
    source = staged / "bench/cursor-vacancy/holdouts.vive"
    source.parent.mkdir(parents=True, exist_ok=True)
    (staged / "std").mkdir(exist_ok=True)
    shutil.copyfile(HERE / "holdouts.vive", source)
    shutil.copyfile(CORE / "std/compaction.vive", staged / "std/compaction.vive")
    export = [BACKEND, "export", source, "vacancy_probe", "vive_vacancy_probe"]
    (output / "unit.c").write_text(run(commands, *export))
    profiles = [("native", [])]
    if sanitize:
        profiles.append(("sanitized", ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]))
    builds = []
    for app, flags in profiles:
        command = [os.getenv("CC", "cc"), "-O2", "-std=c11", "-DVIVE_OBSERVE=0", *flags,
                   "-I", CORE / "runtime", "-I", output, HERE / "audit.c", "-o", output / app]
        run(commands, *command)
        builds.append(list(map(str, command)))
    cases = [(mode, seed, branch) for mode in range(4)
             for seed in (0, 1, 42, MASK - 15, MASK) for branch in (0, 1)]
    wanted = [expected(*case) for case in cases]
    text = "".join(" ".join(map(str, case)) + "\n" for case in cases)
    for app, _ in profiles:
        observed = run(commands, output / app, input=text)
        (output / (app + ".log")).write_text(observed)
        lines = observed.splitlines()
        assert len(lines) == len(cases), (app, len(lines), len(cases))
        for case, line, (fields, events) in zip(cases, lines, wanted):
            parts = line.split()
            got = tuple(map(int, parts[:3]))
            drops = [tuple(map(int, event.split(","))) for event in parts[3:]]
            assert got == fields and drops == events, (app, case, got, drops, fields, events)
    reference = []
    for case, (fields, _) in zip(cases, wanted):
        observed = json.loads(run(commands, BACKEND, "reference", source, "vacancy_probe", *case))
        reference.append(dict(mode=case[0], seed=case[1], branch=case[2], observed=observed))
        assert observed == {"status": "ok", "result": fields[1]}, (case, observed, fields)
    (output / "reference.jsonl").write_text("".join(json.dumps(row) + "\n" for row in reference))
    receipt = {"core": str(CORE), "compiler": str(BACKEND), "export": list(map(str, export)),
               "builds": builds, "cases": len(cases), "reference_cases": len(cases),
               "native_cases": len(cases), "sanitized_cases": len(cases) if sanitize else 0,
               "allocation_denial": "not exercised",
               "coverage": {"0": "four next/keep chains then refused independent fifth resource",
                            "1": "one-versus-two-hole join with external owner refused or inserted",
                            "2": "another cursor cannot donate a hole",
                            "3": "passed-cursor call fills its last hole before external keep"},
               "custody": "Exact allocation-attempt token IDs, ordered (ID,bytes,head) drops and zero live allocations.",
               "resource_scope": "Modes0,2,3 use nondisposable Pending; mode1 uses owning tokens to equalize slot liveness at the join.",
               "rows": [{"mode": mode, "seed": seed, "branch": branch,
                         "expected": fields, "drops": events}
                        for (mode, seed, branch), (fields, events) in zip(cases, wanted)]}
    (output / "results.json").write_text(json.dumps(receipt, indent=2) + "\n")
    checks = "oracle/reference/native/ASan+UBSan" if sanitize else "oracle/reference/native"
    print(f"{len(cases)} cursor vacancy custody cases pass {checks}; artifacts: {output}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true", help="also run all native cases under ASan and UBSan")
    parser.add_argument("--out", type=Path,
                        default=HERE.parents[2] / ".research-cache/cursor-vacancy",
                        help="artifact directory (default: ignored .research-cache/cursor-vacancy)")
    args = parser.parse_args()
    main(args.sanitize, args.out.resolve())
