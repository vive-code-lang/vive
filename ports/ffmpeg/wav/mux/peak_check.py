"""Compare the registered WAV peak meter against the pinned original muxer."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from avutil.local_exports import archive_exports
from upstream.avclient import client_link

ROOTS = tuple("wav_peak_" + name for name in ("init", "deinit", "packet", "frame", "chunk", "accumulate", "emit"))


def client(build, output, unit, includes, archive=None):
    src = (build / "src").resolve()
    cmd = client_link(build)
    at = cmd.index("ffprobe_g")
    cmd[at:at + 1] = [output, "-std=c17", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avformat", "-Wno-parentheses", "-Wno-pointer-sign", "-I", build, "-I", src, "-I", src / "libavformat",
                       "-I", src / "compat/stdbit", "-I", includes, f'-DPEAK_UNIT="{unit}"', HERE / "peak_probe.c"]
    if archive:
        cmd.insert(cmd.index(HERE / "peak_probe.c") + 1, archive)
    subprocess.run(cmd, cwd=build, check=True)


def selected_source(pristine, output):
    text = pristine.read_text()
    start = text.index("static av_cold void wav_deinit")
    end = text.index("static int wav_write_header", start)
    text = text[:start] + "#include <wav_mux/peak_host.h>\n\n" + text[end:]
    start = text.index("    if (wav->write_peak) {", text.index("static int wav_write_packet"))
    end = text.index("    if(pkt->pts", start)
    output.write_text(text[:start] + """    if (wav->write_peak) {
        int result = peak_scan_packet(s, pkt);
        if (result < 0) return result;
    }

""" + text[end:])


def trials():
    data = ("0080ff7f", "0180ff", "7f00010080", "ffff7f018000ff")
    for codec in ("s8", "u8", "s16", "u16"):
        for channels in (1, 2, 3):
            for fmt in (1, 2):
                for ppv in (1, 2):
                    for block in (0, 1, 3, 23):
                        yield (codec, channels, fmt, ppv, block, "only", "interior", *data), None
    for mode in ("calloc-pos", "calloc-neg", "growth-fail", "growth-range", "partial-oom",
                 "stamp-positive", "stamp-negative", "stamp-error"):
        yield ("s16", 1, 2, 2, 2, "only", mode, "0080ff7f", "ff7f"), None
    yield ("alaw", 1, 1, 2, 1, "only", "tight", "01"), None
    for io in ("seek", "pipe", "write-fault", "seek-fault", "reenter"):
        for mode in ("on", "only"):
            yield ("s16", 2, 2, 2, 2, mode, "interior", *data), io


def run(exe, wav, args, io):
    env = dict(os.environ, TZ="UTC")
    if io:
        env["VIVE_WAV_PEAK_AVIO"] = io
    job = subprocess.run([exe, wav, *map(str, args)], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         env=env, check=True)
    # FFmpeg's default log callback includes a process-local AVFormatContext address.
    errors = re.sub(rb" @ (?:0x)?[0-9a-fA-F]+\]", b"]", job.stderr)
    return job.stdout, errors, wav.read_bytes()


def check(build, native, runtime, cc, out):
    out.mkdir(parents=True, exist_ok=True)
    headers = out / "wav_mux"
    headers.mkdir(exist_ok=True)
    for name in ("peak_abi.h", "peak_host.h"):
        shutil.copyfile(HERE / name, headers / name)
    module = HERE / "peak.vive"
    archive = archive_exports(out, native, runtime, cc, "wav_mux/peak_abi.h", "libwavpeak.a",
                              [(module, ROOTS, (module,))])
    pristine, selected = (build / "src/libavformat/wavenc.c").resolve(), out / "wavenc.c"
    selected_source(pristine, selected)
    stock, vive = out / "stock-probe", out / "surface-probe"
    client(build, stock, pristine, out)
    client(build, vive, selected, out, archive)
    expected = subprocess.check_output([stock, "--init-range"])
    actual = subprocess.check_output([vive, "--init-range"])
    if actual != expected or actual.splitlines()[0].split()[1] == actual.splitlines()[1].split()[1]:
        raise ValueError(f"range or allocation failure differs: {actual!r} vs {expected!r}")
    receipts = []
    headers = envelopes = 0
    for args, io in trials():
        a = run(stock, out / "stock.wav", args, io)
        b = run(vive, out / "surface.wav", args, io)
        if a != b:
            (out / "difference-stock.txt").write_bytes(a[0] + a[1])
            (out / "difference-surface.txt").write_bytes(b[0] + b[1])
            raise ValueError(f"peak mismatch: {args}, {io}, equal trace/log/wire: {[x == y for x,y in zip(a,b)]}")
        if io == "reenter" and b"updated block size" not in a[0]:
            raise ValueError("AVIO did not run the option-changing callback")
        headers += b"header 0\n" in a[0]
        envelopes += b"levl" in a[2]
        receipts.append(f"{args} {io} {len(a[2])}")
    # A checked packet must not read past a real backing allocation, offset view, or
    # the only available extent of an unreferenced packet. Two cases border a guard page.
    for backing, packet in (("short","ff7f"), ("before","00"), ("tight","00"),
                            ("unref-tight","00"), ("unref-padded","00")):
        result, _, _ = run(vive, out / "guard.wav", ("s16",1,2,2,1,"only",backing,packet), None)
        if b"packet -1094995529 " not in result:
            raise ValueError(f"unchecked packet extent: {backing} {result!r}")
    (out / "histories.txt").write_text("\n".join(receipts) + "\n")
    print(f"{len(receipts)} stock-exact public histories ({headers} admitted headers, {envelopes} peak chunks), "
          "three allocation/range boundaries, five checked backing refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--native", type=Path, default=HERE.parents[3] / "core/.lake/build/bin/nativeC")
    parser.add_argument("--runtime", type=Path, default=HERE.parents[3] / "core/runtime")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    check(args.stock.resolve(), args.native.resolve(), args.runtime.resolve(), args.cc, args.out.resolve())
