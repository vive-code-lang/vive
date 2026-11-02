"""Collect untimed Callgrind instruction/cache/branch counts inside each collection entry."""
import argparse
import csv
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from oracle import digest


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bin-dir", type=Path, required=True, help="directory produced by run.py")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--profiles", type=Path, help="retain the per-entry Callgrind reports for annotation")
    opts = p.parse_args()
    with opts.out.open("w") as table, tempfile.TemporaryDirectory(prefix="vive-callgrind-") as tmp:
        profiles = opts.profiles or Path(tmp)
        profiles.mkdir(parents=True, exist_ok=True)
        w = csv.writer(table, delimiter="\t", lineterminator="\n")
        events = {"Ir": "instructions", "Dr": "data_reads", "Dw": "data_writes", "D1mr": "sim_L1_read_misses",
                  "D1mw": "sim_L1_write_misses", "Bc": "conditional_branches", "Bcm": "sim_conditional_misses"}
        w.writerow(("case", "records", "reserved", "app", *events.values()))
        for kind, reserve in (("deque", 0), ("map", 1), ("set", 1)):
            for app in ("cpp", "rust", "vive"):
                symbol = ("vive_owned_" if app == "vive" else "run_") + kind
                report = profiles / f"{kind}-{app}-4096-{reserve}.callgrind"
                proc = subprocess.run([
                    "valgrind", "--tool=callgrind", "--quiet", "--cache-sim=yes", "--branch-sim=yes",
                    "--collect-atstart=no", "--toggle-collect=" + symbol, "--callgrind-out-file=" + str(report),
                    opts.bin_dir/f"{kind}-{app}", "4096", str(reserve), "1",
                ], check=True, text=True, stdout=subprocess.PIPE)
                if int(proc.stdout.split()[0]) != digest(kind, 4096):
                    raise ValueError(f"unexpected profile digest for {kind}-{app}")
                fields = dict(line.split(": ", 1) for line in report.read_text().splitlines()
                              if line.startswith(("events: ", "summary: ")))
                counts = dict(zip(fields["events"].split(), map(int, fields["summary"].split())))
                w.writerow((kind, 4096, reserve, app, *(counts[e] for e in events)))
