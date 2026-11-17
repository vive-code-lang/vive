"""Check RealAudio 1.0 decoder packet sequencing, PCM and retained frames."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[2]
sys.path.insert(0, str(PORT))
from upstream.avcodec_client import compile_client

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--candidate", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    a.out.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=a.out) as name:
        temp = Path(name)
        clients = [compile_client(build, HERE/"client.c", temp/k) for k, build in
                   (("stock", a.stock), ("vive", a.candidate))]
        cases = [(seed, fail, scalar, rate) for seed in (1, 23787)
                 for fail in (0, 3, 17) for scalar, rate in ((0, 8000), (1, 90000))]
        def compare(case):
            args = [str(x) for x in case]
            observed = [subprocess.run([c, *args], capture_output=True, check=True) for c in clients]
            x, y = observed
            label = "-".join(args)
            if (x.stdout, x.stderr) != (y.stdout, y.stderr):
                for key, result in zip(("stock", "vive"), observed):
                    (a.out/f"{label}-{key}.txt").write_bytes(result.stdout)
                    (a.out/f"{label}-{key}.err").write_bytes(result.stderr)
                raise ValueError(f"{label} differs; both transcripts are in {a.out}")
            rows = x.stdout.splitlines()
            media = [r for r in rows if r.startswith(b"frame ")]
            if not media or not any(r.startswith(b"held ") for r in rows):
                raise ValueError(f"{label} produced no retained media")
            return dict(seed=case[0], allocation_failure=case[1], scalar=case[2],
                        time_base=case[3], events=len(rows), outputs=len(media),
                        bytes=sum(len(r.rsplit(b" ", 1)[1]) // 2 for r in media), warnings=len(x.stderr.splitlines()))
        with ThreadPoolExecutor() as pool:
            rows = list(pool.map(compare, cases))
    (a.out/"api.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{len(rows)} sequences, {sum(r['outputs'] for r in rows)} decoded frames, "
          f"{sum(r['bytes'] for r in rows)} identical output bytes")

if __name__ == "__main__":
    main()
