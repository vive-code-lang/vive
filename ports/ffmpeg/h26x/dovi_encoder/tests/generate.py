"""Compare registered RPU generation, retained metadata and output ownership across packet histories."""
import argparse
from io import BytesIO
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from upstream.native_probe import compile_unit, relink


def client(build, out, flags):
    out.mkdir()
    obj = out / "generate.o"
    compile_unit(build, "libavcodec/dovi_rpuenc.c", HERE / "generate_client.c", obj, flags)
    exe = out / "generate"
    relink(build, obj, exe, flags, probe=True)
    return exe


def run(exe, *args):
    stream = BytesIO(subprocess.check_output([exe, *args]))
    fields = {}
    while line := stream.readline():
        step, field, size = line.decode().split()
        fields[step, field] = stream.read(int(size))
    return fields


def compare(stock, candidate):
    if stock.keys() != candidate.keys():
        raise AssertionError(f"RPU state or output presence differs: {stock.keys() ^ candidate.keys()}")
    for key, expected in stock.items():
        actual = candidate[key]
        if expected != actual:
            byte = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b),
                        min(len(expected), len(actual)))
            raise AssertionError(f"{key[0]} {key[1]} differs at byte {byte}: "
                                 f"{expected[byte:byte + 12].hex()} vs {actual[byte:byte + 12].hex()}")
    return sum(field == "call" for _, field in stock)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitizers else []
    with TemporaryDirectory() as temp:
        out = Path(temp)
        stock = client(args.stock.resolve(), out / "stock", flags)
        candidate = client(args.candidate.resolve(), out / "candidate", flags)
        count = compare(run(stock), run(candidate))
        cold = run(candidate, "cold")
        print(f"{count} RPU generator calls matched output, retained state and ownership; "
              f"{sum(field == 'rpu' for _, field in cold)} candidate-only cold-history packets passed")


if __name__ == "__main__":
    main()
