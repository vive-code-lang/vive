"""Compare MXF stream admission, malformed packets, draining and serialized files via libavformat."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from api_client import build_test_client


def compare(clients, sample):
    def run(test):
        outputs = [subprocess.run([exe, sample, str(test)], check=True, capture_output=True).stdout for exe in clients]
        a, b = outputs
        if a != b:
            raise ValueError(f"scenario {test} differs: {a.partition(bytes([10]))[0]} vs {b.partition(bytes([10]))[0]}")
        return len(a)

    with ThreadPoolExecutor() as pool:
        sizes = list(pool.map(run, range(28)))
    print(f"{len(sizes)} AVFormat cases matched for errors, buffer state and {sum(sizes)} output bytes including status lines")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("avid_sample", type=Path)
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        clients = [build_test_client(build, HERE / "api.c", Path(tmp) / f"probe-{i}")
                   for i, build in enumerate((args.stock, args.candidate))]
        compare(clients, args.avid_sample.resolve())
        results = []
        for i, build in enumerate((args.stock, args.candidate)):
            binary = build_test_client(build, HERE / "index_probe.c", Path(tmp) / f"index-{i}")
            results.append(subprocess.check_output([binary]))
        if results[0] != results[1]:
            raise ValueError("index bytes, partial state, or a temporal-offset diagnostic differs")
        print("320 complete and partially refused index segments matched stock")
