#!/usr/bin/env python3
"""Rebuild historical C products and compare their sizes or full bytes with a prior run."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import gzip
import json
from pathlib import Path
import tempfile

from prepare import DEFAULT_COMPILERS, historical_compilers
from scoped_audio import ROOT, PINS, application, dump, export
from selected import plan


@dataclass(frozen=True)
class Product:
    compiler: str
    source: str
    procedure: str
    symbol: str
    link_alias: str = ""

    @property
    def path(self):
        return Path(self.compiler) / (self.symbol + "-" + self.procedure + ".c")


def products(app):
    for role in ("pre-affine", "affine", "select-store"):
        for operand in PINS["issuer_operands"]:
            yield Product(role, operand["file"], operand["root"], "vive_port_entry")

    gray = Path("ports/ffmpeg/ffv1/rows/gray.vive")
    ffv1 = [(gray, "ffv1_gray_encode"), (gray, "ffv1_gray_decode"), *plan(app)]
    for role in ("affine", "select-store"):
        for path, name in ffv1:
            yield Product(role, str(path), name, "vive_" + name)

    swr = "ports/ffmpeg/swresample/"
    alias = 'extern __typeof__(vive_swr_fir_integer) vive_port_entry __attribute__((alias("vive_swr_fir_integer")));\n'
    yield Product("pre-affine", swr + "integer.vive", "swr_fir_integer", "vive_port_entry")
    yield Product("affine", swr + "integer.vive", "swr_fir_integer", "vive_swr_fir_integer", alias)
    yield Product("affine", swr + "fir.vive", "swr_fir_s16", "vive_swr_fir_s16")
    yield Product("affine", swr + "point.vive", "swr_point", "vive_swr_point")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compilers", type=Path, default=DEFAULT_COMPILERS)
    parser.add_argument("--application", type=Path)
    parser.add_argument("--base-source", type=Path)
    parser.add_argument("--reference", type=Path, help="prior compiler-products output for full byte comparison")
    parser.add_argument("--original", action="store_true", help="all 93 original C products")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--out", type=Path, default=Path(tempfile.gettempdir()) / "vive-scoped-compiler-products")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    app = application(out, args.application)
    binaries = historical_compilers(args.compilers, args.jobs, args.base_source)
    operands = list(products(app))
    if not args.original:
        operands = [row for row in operands if row.procedure in ("swr_fir_integer", "ffv3_plane", "encode")]
    receipt = ROOT / "benchmarks/results/2026-11-02-history/evidence/ffmpeg/scoped-audio-exports.json.gz"
    original = json.loads(gzip.decompress(receipt.read_bytes()))["public_compiler_source_reconstruction"]["products"]
    lengths = {(row["compiler"], row["symbol"], row["procedure"]): row["linked_c_unit_bytes"] for row in original}

    def compare(row):
        emitted = export(binaries[row.compiler], app / row.source, row.procedure, row.symbol, app / "core/std").encode()
        linked = emitted + row.link_alias.encode()
        output = out / row.path
        output.parent.mkdir(exist_ok=True)
        output.write_bytes(linked)
        if len(linked) != lengths[row.compiler, row.symbol, row.procedure]:
            raise ValueError(f"{row.path} differs from its measured C size")
        if args.reference and linked != (args.reference / row.path).read_bytes():
            raise ValueError(f"{row.path} differs from the supplied reference C")
        return {"compiler": row.compiler, "source": row.source, "procedure": row.procedure,
                "symbol": row.symbol, "emitted_c_bytes": len(emitted), "linked_c_unit_bytes": len(linked),
                "byte_identical": True if args.reference else None}

    with ThreadPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(compare, operands))
    dump(out / "result.json", {"application": PINS["application"], "public_base": PINS["public_compiler_base"], "products": rows})
    comparison = "bytes" if args.reference else "sizes"
    print(f"{len(rows)} public-source exports reproduced the recorded {comparison}")


if __name__ == "__main__":
    main()
