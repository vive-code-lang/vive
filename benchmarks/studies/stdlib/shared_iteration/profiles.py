"""Count instructions inside one complete checked, Rust or C++ collection history."""

from concurrent.futures import ThreadPoolExecutor
import subprocess


def collect(args, work, products, expected, cases, arms):
    directory = work / "profiles"
    directory.mkdir(parents=True, exist_ok=True)

    def profile(job):
        case, arm = job
        family, n, mode, passes = case
        program, treatment = products[arm]
        symbol = f"clock::{family}*" if arm == "rust" else f"vive_{family}"
        raw = directory / f"{family}-{n}-{mode}-{passes}-{arm}.callgrind"
        command = [args.valgrind, "--tool=callgrind", "--collect-atstart=no",
                   "--toggle-collect=" + symbol, "--callgrind-out-file=" + str(raw)]
        if args.cache_sim:
            command += ["--cache-sim=yes", "--branch-sim=yes"]
        proc = subprocess.run([*command, program, family, treatment, str(n), str(mode), str(passes), "1"],
                              capture_output=True, text=True, check=True)
        digest = int(proc.stdout.split()[1])
        if digest != expected[case]:
            raise ValueError(f"{case} {arm} returned {digest}, expected {expected[case]}")
        lines = raw.read_text().splitlines()
        names = next(line.split()[1:] for line in lines if line.startswith("events:"))
        totals = next(line.split()[1:] for line in lines if line.startswith("totals:"))
        counters = dict(zip(names, map(int, totals), strict=True))
        if not counters["Ir"]:
            raise ValueError(f"Callgrind collected no instructions for {symbol} in {raw}")
        return {"case": case, "arm": arm, "symbol": symbol, "digest": digest, "events": counters}

    with ThreadPoolExecutor(args.jobs) as pool:
        return list(pool.map(profile, ((case, arm) for case in cases for arm in arms)))
