"""Compare each registered macroblock's complete prediction state, including refusals."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT / "upstream"))
from qoi_upstream_check import link_line


def decoders(stock, exports, work, cc):
    src = (stock / "src").resolve()
    body = (src / "libavcodec/h264_cabac.c").read_text()
    entry = body.index("int ff_h264_decode_mb_cabac(")
    start = body.index("    fill_decode_caches(h, sl, mb_type);", entry)
    end = body.index("    if( !IS_INTRA16x16( mb_type ) )", start)
    # Give the stock block the same observation point on its early exits.
    original = """static int ff_vive_avc_prediction(const H264Context *h, H264SliceContext *sl,
                               int *type, int partition_count, int *allow)
{
    const SPS *sps = h->ps.sps;
    int mb_type = *type, dct8x8_allowed = *allow, mb_xy = sl->mb_xy;
    int decode_chroma = sps->chroma_format_idc == 1 || sps->chroma_format_idc == 2;
""" + body[start:end] + """    *type = mb_type;
    *allow = dct8x8_allowed;
    return 0;
}
"""
    observe = """    {
        int original_type = mb_type;
        int ret = ff_vive_avc_prediction(h, sl, &mb_type, partition_count, &dct8x8_allowed);
        avc_trace_prediction(h, sl, original_type, mb_type, partition_count, dct8x8_allowed, ret);
        if (ret < 0)
            return ret;
    }
"""
    plan = link_line(stock)
    result = []
    for name, impl in (("stock", original), ("checked", '#include "avc_cabac_prediction_adapter.h"\n')):
        folder = work / name
        folder.mkdir(exist_ok=True)
        c, obj, ffmpeg = folder / "decoder.c", folder / "h264_cabac.o", folder / "ffmpeg"
        c.write_text(body[:entry] + '#include "prediction_probe.h"\n' + impl
                     + body[entry:start] + observe + body[end:])
        subprocess.run([cc, "-std=c17", "-O2", "-DHAVE_AV_CONFIG_H", "-I", HERE, "-I", HERE.parent,
                        "-I", exports, "-I", stock, "-I", src, "-I", src / "libavcodec",
                        "-c", c, "-o", obj], check=True)
        link = plan.copy()
        link[link.index("-o") + 1] = ffmpeg
        objects = [obj, *([exports / "libvive_avc_cabac.a"] if name == "checked" else [])]
        subprocess.run([link[0], *objects, *link[1:]], cwd=stock, check=True)
        result.append(ffmpeg)
    return result


def observations(streams, label):
    tally = Counter()
    with streams[0].open("rb") as reference, streams[1].open("rb") as checked:
        index = 0
        while True:
            header = reference.read(4)
            if header != checked.read(4):
                raise AssertionError(f"{label}: record length differs at macroblock {index}")
            if not header:
                return tally
            size, = struct.unpack("=I", header)
            old, new = reference.read(size), checked.read(size)
            if old != new:
                offset = next(i for i, pair in enumerate(zip(old, new)) if pair[0] != pair[1])
                raise AssertionError(f"{label}: macroblock {index} differs at record byte {offset}")
            status, before, after, parts = struct.unpack_from("=4i", old)
            if status:
                tally[f"refused({status})"] += 1
            if before & 7:
                tally["intra"] += 1
            elif parts == 4:
                tally["subpartitioned"] += 1
            elif before & 256:
                tally["direct"] += 1
            else:
                tally["partitioned"] += 1
            index += 1


def compare(programs, source, work, cpuflags, fault=""):
    streams = []
    results = []
    label = (source.name, cpuflags, fault)
    for exe in programs:
        trace = work / (exe.parent.name + ".trace")
        trace.write_bytes(b"")
        command = [exe, "-v", "error", "-threads", "1", *cpuflags, "-f", "h264", "-i", source,
                   "-map", "0:v", "-fps_mode", "passthrough", "-f", "framecrc", "pipe:1"]
        env = {**os.environ, "VIVE_AVC_PREDICTION_TRACE": str(trace),
               "VIVE_AVC_PREDICTION_FAULT": fault}
        proc = subprocess.run(command, capture_output=True, env=env)
        results.append((proc.returncode, proc.stdout, re.sub(rb" @ 0x[\da-f]+", b" @", proc.stderr)))
        streams.append(trace)
    if results[0] != results[1] or not fault and (results[0][0] or not results[0][1]):
        raise AssertionError(f"{label}: decode status, framecrc, or diagnostics differ")
    return observations(streams, label)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path, help="configured stock FFmpeg 8.1.1 build")
    cli.add_argument("exports", type=Path, help="registered AVC CABAC link directory")
    cli.add_argument("samples", type=Path, nargs="*")
    cli.add_argument("--cc", default=os.getenv("CC", "cc"))
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        programs = decoders(args.stock.resolve(), args.exports.resolve(), work, args.cc)
        samples = sorted((PORT / "h264_pred_streams").glob("*.h264")) + args.samples
        tally = Counter()
        for flags in ([], ["-cpuflags", "0"]):
            for sample in samples:
                tally.update(compare(programs, sample, work, flags))
        print(f"{len(samples)} streams at default and scalar CPU settings matched: {dict(tally)}")
        for fault in ("ref:2", "mvd:3", "mvd:4"):
            refused = Counter()
            for sample in samples:
                refused.update(compare(programs, sample, work, [], fault))
            if not any(name.startswith("refused(") for name in refused):
                raise AssertionError(f"{fault}: corpus did not reach the injected refusal")
            print(f"{fault}: {dict(refused)}")


if __name__ == "__main__":
    main()
