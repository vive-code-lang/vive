"""Compare stream-info finalization, cleanup and failure ordering to pinned demux.c."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from native_exports import export_sources
from upstream.avclient import client_link


def check(stock, out, core, native):
    out.mkdir(exist_ok=True, parents=True)
    src = (stock / "src").resolve()
    demux = (src / "libavformat/demux.c").read_text()
    finish, cleanup = demux.split("    ff_rfps_calculate(ic);\n", 1)[1].split("find_stream_info_err:\n", 1)
    cleanup = cleanup.split("unref_then_goto_end:", 1)[0]
    (out / "finish_stock.inc").write_text(
        "static int stock_finish(AVFormatContext *ic, int64_t old_offset, int64_t probesize, int ret) {\n"
        "    int err;\n" + finish.replace("goto find_stream_info_err;", "return ret;") + "    return ret;\n}\n"
        "static int stock_cleanup(AVFormatContext *ic, int ret, int count) {\n" + cleanup + "}\n")
    # Share the production AVStream handles and codec callbacks with the checked roots.
    host = (HERE / "open_host.h").read_text()
    funcs = [re.search(r"^static .*\*" + name + r"\([^\n]+", host, re.M).group() for name in
             ("dopen_stream", "dopen_ctx")]
    for name in ("stream_count", "stream_at", "is_open", "close_decoder", "copy_parameters"):
        funcs.append(re.search(r"^bool ff_vive_dopen_" + name + r"\(.*?^}", host, re.M | re.S).group())
    (out / "finish_open.inc").write_text("\n\n".join(funcs))
    source = HERE / "finish.vive"
    roots = ("demux_finish_finish", "demux_finish_cleanup")
    checked = export_sources(native, out, [(source, roots)], grants=("--trust-foreign-module", source))
    link = client_link(stock)
    exe = out / "finish-probe"
    pos = link.index("ffprobe_g")
    link[pos:pos + 1] = [exe, "-std=c17", "-I", core / "runtime", "-I", HERE, "-I", stock,
                         "-I", src, "-I", src / "compat/stdbit", "-I", out, "-include", HERE / "finish_abi.h",
                         HERE / "finish_probe.c", *checked]
    subprocess.run(link, cwd=stock, check=True)
    traces = []
    for mode in ("stock", "surface"):
        trace = subprocess.check_output([exe, mode])
        (out / (mode + ".trace")).write_bytes(trace)
        traces.append(trace.splitlines())
    stock_rows, surface_rows = traces
    if stock_rows != surface_rows:
        i = next((i for i, (s, v) in enumerate(zip(*traces)) if s != v), min(map(len, traces)))
        raise ValueError((i, stock_rows[i:i + 1], surface_rows[i:i + 1]))
    print(f"{sum(s.startswith(b'case ') for s in stock_rows)} stream-info finalization cases, "
          f"{len(stock_rows)} matching callback and state observations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--core", default=HERE.parents[3] / "core", type=Path)
    parser.add_argument("--native", type=Path)
    args = parser.parse_args()
    core = args.core.resolve()
    check(args.stock.resolve(), args.out.resolve(), core, args.native or core / ".lake/build/bin/nativeC")
