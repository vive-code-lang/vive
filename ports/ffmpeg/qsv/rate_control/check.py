"""Compare Quick Sync rate negotiation, mutations and diagnostics against stock."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from qsv.probe import compare

if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("link", type=Path)
    cli.add_argument("--sdk", type=Path, required=True)
    args = cli.parse_args()
    source = (args.stock / "src/libavcodec/qsvenc.c").read_text()
    select = source[source.index("static int select_rc_mode("):source.index("static int check_enc_param(")]
    gop = source[source.index("static int is_strict_gop("):source.index("static int init_video_param_jpeg(")]
    init = source[source.index("static int init_video_param("):source.index("static int qsv_retrieve_enc_jpeg_params(")]
    rows = compare(args.stock, args.sdk, args.link / "libvive_qsv_rate.a", HERE / "rate_probe.c",
                   {"qsv-rate-native.inc": select, "qsv-gop-native.inc": gop, "qsv-init-native.inc": init})
    initializers = [row.split(maxsplit=6) for row in rows if row.startswith("init ")]
    print(f"{len(rows) - len(initializers)} rate-control decisions matched across both SDK capability configurations")
    if initializers:
        accepted = 0
        for _, codec, scenario, _, status, queries, _ in initializers:
            if int(scenario) < 5:
                if (int(status), int(queries)) != (0, 1):
                    raise AssertionError(f"codec {codec}, scenario {scenario} did not reach the SDK query")
                accepted += 1
            elif int(status) >= 0 or int(queries) != 0:
                raise AssertionError(f"codec {codec}, scenario {scenario} did not reject conflicting controls")
        print(f"{len(initializers)} initializer calls matched, {accepted} complete SDK parameter sets")
