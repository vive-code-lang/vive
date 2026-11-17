"""Compare each checked helper against the pinned FFmpeg header on this host."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FFMPEG = HERE.parents[3]
sys.path.insert(0, str(FFMPEG))
from aac.encoder.quant_state.metrics.build import groups, install
from avutil.local_exports import archive_exports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured stock FFmpeg build directory")
    parser.add_argument("out", type=Path)
    parser.add_argument("--core", type=Path, default=FFMPEG.parents[1] / "core")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    install(out)
    core = args.core.resolve()
    lib = archive_exports(out, core / ".lake/build/bin/nativeC", core / "runtime", args.cc,
                          "vive_aac_quant_metrics.h", "libmetrics.a", groups())
    rule = (".PHONY: quant-metrics-probe\n"
            "quant-metrics-probe: $(FF_DEP_LIBS)\n"
            "\t$(CC) $(CCFLAGS) $(LDFLAGS) $(LDEXEFLAGS) -I\"$(METRIC_OUT)\" "
            "-o \"$(METRIC_OUT)/probe\" \"$(METRIC_SOURCE)\" \"$(METRIC_LIB)\" "
            "$(FF_DEP_LIBS) $(FF_EXTRALIBS)\n")
    subprocess.run(["make", "-s", "-C", args.stock, "-f", "Makefile", "-f", "-",
                    f"METRIC_OUT={out}", f"METRIC_SOURCE={HERE/'probe.c'}",
                    f"METRIC_LIB={lib}", "quant-metrics-probe"], input=rule, text=True, check=True)
    subprocess.run([out / "probe"], check=True)


if __name__ == "__main__":
    main()
