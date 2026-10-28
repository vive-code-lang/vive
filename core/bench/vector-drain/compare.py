"""Compare two prebuilt Vec drain implementations with the same stock Rust executables."""
import argparse
from pathlib import Path

from measure import model
from paired_lifecycle import compare_products


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("eager", "out"):
        parser.add_argument("--" + flag, type=Path, required=True)
    parser.add_argument("--candidate", "--deferred", type=Path, required=True)
    parser.add_argument("--candidate-name", choices=("deferred", "first"), default="deferred")
    parser.add_argument("--extra", action="store_true", help="Compare the four additional range shapes")
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--target-ms", type=int, default=175)
    args = parser.parse_args()
    modes = range(8, 12) if args.extra else range(8)
    compare_products(args.out.resolve(), ("eager", args.eager), (args.candidate_name, args.candidate),
                     ("drain_word", "drain_owner"), modes, model, args.cpu, args.target_ms, 237127)


if __name__ == "__main__":
    main()
