"""Compare the Layer III presentation client to pinned FFmpeg file and pipe commands."""
import argparse
import ctypes.util
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from ports.ffmpeg.mpaudio.check import corpus
from ports.ffmpeg.mpaudio.reference import CASES, encode, lame_library
from ports.ffmpeg.upstream.build import CACHE, PIN

UNKNOWN = -(1 << 63)
OUTPUTS = ("s16le", "f32le")
DECODERS = ("default", "mp3", "mp3float")
SAN = ("-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer")

DRIVER = r'''#include "client.h"
#include <assert.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <libavutil/log.h>
#ifdef CHECK_SOURCE
void check_source_begin(void);
void check_source_end(void);
#endif

static void packet(void *opaque, const struct MpaPacket *p) {
    fprintf(opaque, "P %" PRId64 " %d %" PRId64 " %" PRId64 " %" PRId64 " %u %u\n",
            p->position, p->size, p->pts, p->dts, p->duration, p->skip, p->discard);
}

int main(int argc, char **argv) {
    assert(argc == 5);
    av_log_set_level(AV_LOG_ERROR);
    bool pipe = !strcmp(argv[1], "-");
    FILE *in = pipe ? stdin : fopen(argv[1], "rb");
    FILE *pcm = !strcmp(argv[4], "-") ? stdout : fopen(argv[4], getenv("MPA_CLIENT_READONLY_SINK") ? "rb" : "wb");
    assert(in && pcm);
    enum MpaDecoder decoder = !strcmp(argv[2], "mp3") ? MPA_FIXED :
                              !strcmp(argv[2], "mp3float") ? MPA_FLOAT : MPA_DEFAULT;
    enum MpaOutput output = !strcmp(argv[3], "s16le") ? MPA_S16LE : MPA_F32LE;
    struct MpaClient *c = NULL;
    int ret = mpa_client_open(&c, in, !pipe, decoder, output);
    if (ret < 0) {
        assert(!c);
        fprintf(stderr, "OPEN %d\n", ret);
    } else if (getenv("MPA_CLIENT_WRITE")) {
        ret = mpa_client_write(c, pcm);
        mpa_client_close(&c);
        fprintf(stderr, "E %d\n", ret);
    } else {
        struct MpaTimeline t = mpa_client_timeline(c);
        fprintf(stderr, "T %d %d %" PRId64 " %" PRId64 " %s %s\n", t.numerator, t.denominator,
                t.start, t.duration, mpa_client_route(c), mpa_client_decoder(c));
        mpa_client_observe(c, packet, stderr);
#ifdef CHECK_SOURCE
        check_source_begin();
#endif
        struct MpaFrame held = {0}, frame = {0}, before;
        uint8_t *original = NULL;
        for (;;) {
            frame = (struct MpaFrame){.samples = -181, .bytes = 49153};
            before = frame;
            ret = mpa_client_next(c, &frame);
            if (ret <= 0) break;
            assert(frame.bytes == (size_t)frame.samples * frame.channels * (output == MPA_S16LE ? 2 : 4));
            assert(fwrite(frame.data, 1, frame.bytes, pcm) == frame.bytes);
            fprintf(stderr, "F %d %d %d %" PRId64 " %" PRId64 " %" PRId64 "\n",
                    frame.samples, frame.channels, frame.rate, frame.pts, frame.dts, frame.duration);
            if (!original) {
                held = frame;
                original = malloc(held.bytes);
                assert(original);
                memcpy(original, held.data, held.bytes);
            } else mpa_client_frame_release(&frame);
        }
        assert(frame.samples == before.samples && frame.bytes == before.bytes && !frame.owner);
        assert(mpa_client_next(c, &frame) == ret && frame.samples == before.samples && !frame.owner);
        mpa_client_close(&c);
        assert(!c);
        if (original) {
            assert(!memcmp(original, held.data, held.bytes));
            fprintf(stderr, "HELD %zu\n", held.bytes);
            mpa_client_frame_release(&held);
            assert(!held.data && !held.owner);
            free(original);
        }
#ifdef CHECK_SOURCE
        check_source_end();
#endif
        fprintf(stderr, "E %d\n", ret);
    }
    assert(fileno(in) >= 0 && !fclose(in));
    assert(!fclose(pcm));
    return ret < 0 ? 23 : 0;
}
'''

FORWARD = r'''#include "adapter_vive.h"
#include <stdio.h>
#include <stdlib.h>
bool real_vive_mpa_header(const uint8_t *,size_t,uint8_t *,size_t,uint64_t *);
bool real_vive_mp3_side_info(const uint8_t *,size_t,uint8_t *,size_t,uint64_t *,uint64_t *);
static unsigned active, headers, sides, fail;
void check_source_begin(void) {
    active = 1;
    const char *s = getenv("MPA_CLIENT_FAIL_SIDE");
    if (s) fail = (unsigned)atoi(s);
}
void check_source_end(void) { fprintf(stderr, "CALLS %u %u\n", headers, sides); }
bool vive_mpa_header(const uint8_t *p,size_t n,uint8_t *out,size_t size,uint64_t *bytes) {
    if (active) ++headers;
    return real_vive_mpa_header(p,n,out,size,bytes);
}
bool vive_mp3_side_info(const uint8_t *p,size_t n,uint8_t *out,size_t size,uint64_t *end,uint64_t *back) {
    if (active && ++sides == fail) return false;
    return real_vive_mp3_side_info(p,n,out,size,end,back);
}
'''


def compile_clients(root, out, cc, sanitize):
    driver, forward = out/"driver.c", out/"forward.c"
    driver.write_text(DRIVER)
    forward.write_text(FORWARD)
    command_main = out/"command-main.c"
    command_main.write_text('#include "command.h"\nint main(int n, char **args) {\n'
                            '    return mpa_command_requested(n, args) ? mpa_command(n, args) : 2;\n}\n')
    # Link the actual common output opener from the application, discarding
    # unrelated application entry points and their optional codec dependencies.
    common = out/"common-output.o"
    subprocess.run([cc, "-std=c11", "-O2", "-ffunction-sections", "-fdata-sections", "-Dmain=other_commands",
                    *(SAN if sanitize else ()), "-c", HERE.parent/"main.c", "-o", common], check=True)
    gc = "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--gc-sections"
    bins = {}
    commands = {}
    for mode in ("stock", "vive", "observed"):
        build = root / ("stock" if mode == "stock" else "vive")
        config = dict(line.split("=", 1) for line in (build/"ffbuild/config.mak").read_text().splitlines()
                      if line.startswith("EXTRALIBS-"))
        names = ("avformat", "avcodec", "swresample", "avutil")
        libs = [build/f"lib{lib}/lib{lib}.a" for lib in names]
        extras = sum((shlex.split(config["EXTRALIBS-" + lib]) for lib in names), [])
        flags = [cc, "-std=c11", "-O2", *(SAN if sanitize else ())]
        sources = [driver, HERE/"client.c"]
        if mode == "observed":
            flags.append("-DCHECK_SOURCE")
            sources.append(forward)
            for name in ("mpa_header", "mp3_side_info"):
                dest = out/(name + ".o")
                subprocess.run([*flags, "-I", ROOT/"core/runtime", f"-Dvive_{name}=real_vive_{name}", "-c",
                                root/"link"/(name + ".c"), "-o", dest], check=True)
                sources.append(dest)
        bins[mode] = out/("client-" + mode)
        subprocess.run([*flags, "-I", HERE, "-I", build, "-I", (build/"src").resolve(), *sources,
                        *libs, "-L" + str(root/"link"), *extras, "-o", bins[mode]], check=True)
        if mode != "observed":
            commands[mode] = out/("command-" + mode)
            subprocess.run([*flags, "-I", HERE, "-I", build, "-I", (build/"src").resolve(), gc, command_main, common,
                            HERE/"client.c", HERE/"command_args.c", HERE/"command.c", *libs, "-L" + str(root/"link"), *extras,
                            "-o", commands[mode]], check=True)
    return bins, commands


def run_input(argv, source, pipe, env=None):
    if not pipe:
        return subprocess.run(argv, capture_output=True, env=env)
    # A separate producer keeps a long stdout or diagnostic trace from blocking
    # the thread that feeds stdin on platforms with small pipe buffers.
    with subprocess.Popen(["cat", source], stdout=subprocess.PIPE) as feed:
        try:
            result = subprocess.run(argv, stdin=feed.stdout, capture_output=True, env=env)
        finally:
            feed.stdout.close()
        if not result.returncode:
            assert feed.wait() == 0
    return result


def cli(binary, source, pipe, args, prefix=()):
    return run_input([binary, "-v", "error", *prefix, "-f", "mp3", "-i", "pipe:0" if pipe else source, *args], source, pipe)


def oracle(root, path, pipe, ffprobe=None):
    keys = ("stream=sample_rate,time_base,start_pts,duration_ts:packet=pts,dts,pos,size,duration:"
            "packet_side_data=skip_samples,discard_padding:frame=pts,pkt_dts,duration,nb_samples,channels")
    res = cli(ffprobe or root/"stock/ffprobe", path, pipe, ["-show_streams", "-show_packets", "-show_frames",
                                               "-show_entries", keys, "-of", "json"])
    res.check_returncode()
    probe = json.loads(res.stdout)
    stream = probe["streams"][0]
    packets, frames = [], []
    for row in probe["packets_and_frames"]:
        if row["type"] == "packet":
            side = next((s for s in row.get("side_data_list", ()) if "skip_samples" in s), {})
            packets.append([int(row[k]) for k in ("pos", "size", "pts", "dts", "duration")] +
                           [side.get("skip_samples", 0), side.get("discard_padding", 0)])
        else:
            frames.append([row["nb_samples"], row["channels"], int(stream["sample_rate"]),
                           row["pts"], row["pkt_dts"], row["duration"]])
    clock = [*map(int, stream["time_base"].split("/")), stream.get("start_pts", UNKNOWN), stream.get("duration_ts", UNKNOWN)]
    return clock, packets, frames


def decode(exe, source, pipe, decoder, output, dest=None, env=None):
    res = run_input([exe, "-" if pipe else source, decoder, output, dest or "-"], source, pipe, os.environ | (env or {}))
    if res.returncode not in (0, 23):
        raise RuntimeError((exe, source.name, res.returncode, res.stderr[-2200:]))
    rows = {}
    for line in res.stderr.decode().splitlines():
        if line.split() and line.split()[0] in ("T", "P", "F", "E", "OPEN", "HELD", "CALLS"):
            tag, *words = line.split()
            rows.setdefault(tag, []).append(words if tag == "T" else list(map(int, words)))
    return res.returncode, rows, dest.read_bytes() if dest else res.stdout


def extra_samples(dest, lame):
    lib = lame_library(lame)
    assert lib.get_lame_version().decode() == "3.100"
    known = {(rate, ch) for _, rate, ch, *_ in CASES}
    cases = []
    for rate in (8000, 11025, 12000, 16000, 22050, 24000, 32000, 44100, 48000):
        for channels in (1, 2):
            if (rate, channels) in known:
                continue
            row = (f"rate-{rate}-{channels}ch", rate, channels, 64 if rate <= 24000 else 128,
                   3 if channels == 1 else 1, False, False, False)
            path, _ = encode(lib, row, dest)
            cases.append(path)
    return cases


def qualify(root, bins, commands, fixtures, out):
    report = []
    for path in fixtures:
        item = {"input": path.name, "modes": {}}
        for pipe in (False, True):
            mode = "pipe" if pipe else "file"
            clock, packets, frames = oracle(root, path, pipe)
            assert packets and frames
            for decoder in DECODERS:
                for fmt in OUTPUTS:
                    src = [] if decoder == "default" else ["-c:a", decoder]
                    wire = cli(root/"stock/ffmpeg", path, pipe, ["-c:a", "pcm_" + fmt, "-f", fmt, "pipe:1"], src)
                    wire.check_returncode()
                    cmd = run_input([commands["vive"], "-v", "error", "-f", "mp3", *src, "-i", "pipe:0" if pipe else path,
                                     "-c:a", "pcm_" + fmt, "-f", fmt, "pipe:1"], path, pipe)
                    assert cmd.returncode == 0 and cmd.stdout == wire.stdout, (path.name, mode, decoder, fmt, "command")
                    for implementation in ("stock", "vive"):
                        # Exercise actual disk output too, choosing one format per input transport.
                        dest = out/"last.pcm" if (fmt == OUTPUTS[pipe]) else None
                        status, rows, pcm = decode(bins[implementation], path, pipe, decoder, fmt, dest)
                        route = "stock-libavcodec" if implementation == "stock" else "registered-hybrid"
                        assert (status, rows.get("E")) == (0, [[0]]), (path.name, mode, decoder, fmt, implementation, rows.get("OPEN"))
                        expected_decoder = "mp3float" if decoder == "default" else decoder
                        assert rows["T"] == [[*map(str, clock), route, expected_decoder]]
                        assert rows["P"] == packets and rows["F"] == frames, (path.name, mode, "clock")
                        assert pcm == wire.stdout, (path.name, mode, decoder, fmt, implementation, len(pcm), len(wire.stdout))
                        assert rows["HELD"] == [[frames[0][0]*frames[0][1]*(2 if fmt == "s16le" else 4)]]
            status, observed, _ = decode(bins["observed"], path, pipe, "mp3float", "f32le")
            assert status == 0 and observed["CALLS"] == [[len(packets), len(packets)]]
            item["modes"][mode] = {"time_base": clock[:2], "start_pts": clock[2],
                "duration_ts": None if clock[3] == UNKNOWN else clock[3], "packets": len(packets),
                "frames": len(frames), "samples_per_channel": sum(f[0] for f in frames),
                "channels": frames[0][1], "sample_rate": frames[0][2],
                "packet_skip_discard": [sum(p[i] for p in packets) for i in (-2, -1)],
                "first_packet": packets[0], "last_packet": packets[-1],
                "first_frame": frames[0], "last_frame": frames[-1], "header_side_calls": observed["CALLS"][0]}
        print(path.name, item["modes"]["file"]["samples_per_channel"], item["modes"]["pipe"]["samples_per_channel"], flush=True)
        report.append(item)
    return report


def controls(root, bins, base, out):
    refused = []
    for name, raw in (("empty", b""), ("truncated-header", base.read_bytes()[:3]), ("non-audio", b"No MPEG frame."*200)):
        path = out/(name + ".mp3")
        path.write_bytes(raw)
        for pipe in (False, True):
            reference = cli(root/"stock/ffmpeg", path, pipe, ["-f", "s16le", "pipe:1"])
            assert reference.returncode and not reference.stdout
            for exe in bins.values():
                status, rows, pcm = decode(exe, path, pipe, "default", "s16le")
                assert status == 23 and "OPEN" in rows and not pcm
            refused.append({"source": name, "transport": "pipe" if pipe else "file", "open_error": rows["OPEN"][0][0]})
    retained = []
    for pipe in (False, True):
        for number in (1, 3):
            _, _, full = decode(bins["stock"], base, pipe, "mp3", "s16le")
            status, rows, pcm = decode(bins["observed"], base, pipe, "mp3", "s16le", env={"MPA_CLIENT_FAIL_SIDE": str(number)})
            assert status == 23 and rows["E"][0][0] < 0 and rows["CALLS"] == [[number, number]]
            assert len(rows.get("F", [])) == number-1 and pcm == full[:len(pcm)]
            assert bool(rows.get("HELD")) == bool(number-1)
            retained.append({"source_refusal_packet": number, "transport": "pipe" if pipe else "file",
                             "published_frames": len(rows.get("F", [])), "retained_pcm_bytes": len(pcm), "error": rows["E"][0][0]})
    # The fourth protected MPEG-1 stereo header has four bytes of header,
    # two bytes of CRC and 32 of side information. Stock pads a short side.
    _, packets, _ = oracle(root, base, False)
    original = base.read_bytes()
    short = []
    for size in (37, 38):
        path = out/f"side-{size}.mp3"
        path.write_bytes(original[:packets[3][0] + size])
        for pipe in (False, True):
            _, packet_rows, frame_rows = oracle(root, path, pipe)
            assert len(packet_rows) == 4 and packet_rows[-1][1] == size
            for decoder, fmt in (("mp3", "s16le"), ("mp3float", "f32le")):
                wire = cli(root/"stock/ffmpeg", path, pipe, ["-f", fmt, "pipe:1"], ["-c:a", decoder])
                wire.check_returncode()
                status, rows, pcm = decode(bins["observed"], path, pipe, decoder, fmt)
                assert status == 0 and pcm == wire.stdout and rows["P"] == packet_rows and rows["F"] == frame_rows
                assert rows["CALLS"] == [[4, 3 if size == 37 else 4]]
                short.append({"terminal_packet_bytes": size, "transport": "pipe" if pipe else "file", "decoder": decoder,
                              "header_side_calls": rows["CALLS"][0], "frames": len(frame_rows), "pcm_bytes": len(pcm)})
    malformed = bytearray(original)
    side = packets[2][0] + 6
    malformed[side + 4] = 255
    malformed[side + 5] |= 128  # granule big_values exceeds the MPEG limit
    path = out/"invalid-granule.mp3"
    path.write_bytes(malformed)
    natural = []
    for pipe in (False, True):
        for decoder, fmt in (("mp3", "s16le"), ("mp3float", "f32le")):
            wire = cli(root/"stock/ffmpeg", path, pipe, ["-f", fmt, "pipe:1"], ["-xerror", "-c:a", decoder])
            assert wire.returncode != 0
            for exe in bins.values():
                status, rows, pcm = decode(exe, path, pipe, decoder, fmt)
                assert status == 23 and len(rows["F"]) == 2 and pcm == wire.stdout
            natural.append({"transport": "pipe" if pipe else "file", "decoder": decoder,
                            "input": "third packet invalid big_values", "retained_pcm_bytes": len(pcm), "error": rows["E"][0][0]})
    writes = []
    for pipe in (False, True):
        for fmt in OUTPUTS:
            wire = cli(root/"stock/ffmpeg", base, pipe, ["-f", fmt, "pipe:1"])
            wire.check_returncode()
            for dest in (None, out/"drain.pcm"):
                status, rows, pcm = decode(bins["vive"], base, pipe, "default", fmt, dest, {"MPA_CLIENT_WRITE":"1"})
                assert status == 0 and rows["E"] == [[0]] and pcm == wire.stdout
                writes.append({"input": "pipe" if pipe else "file", "output": "file" if dest else "pipe", "format": fmt,
                               "bytes": len(pcm)})
    clean = out/"readonly-output"
    clean.write_bytes(b"retained raw destination")
    status, rows, contents = decode(bins["vive"], base, False, "default", "s16le", clean,
                                    {"MPA_CLIENT_WRITE":"1", "MPA_CLIENT_READONLY_SINK":"1"})
    assert status == 23 and rows["E"][0][0] < 0 and contents == b"retained raw destination"
    write_error = rows["E"][0][0]
    for pipe in (False, True):
        expected = cli(root/"stock/ffmpeg", path, pipe, ["-f", "s16le", "pipe:1"], ["-xerror", "-c:a", "mp3"])
        status, _, pcm = decode(bins["vive"], path, pipe, "mp3", "s16le", env={"MPA_CLIENT_WRITE":"1"})
        assert expected.returncode and status == 23 and pcm == expected.stdout
    return {"refused_inputs": refused, "source_refusals": retained, "short_side_boundary": short,
            "malformed_packet": natural, "public_writes": writes, "retained_read_only_sink_error": write_error}


def registered_imports(root):
    found = {}
    for name in ("fixed", "float"):
        obj = root/f"vive/libavcodec/mpegaudiodec_{name}.o"
        lines = subprocess.check_output(["nm", "-u", obj], text=True).splitlines()
        symbols = [s.split()[-1].lstrip("_") for s in lines if "vive_" in s]
        found[name] = sorted(symbols)
    return found


def command_controls(root, commands, base, out):
    immutable = base.read_bytes()
    source = out/"command-input.mp3"
    source.write_bytes(immutable)
    dest = out/"command-output.pcm"
    args = ["-f", "mp3", "-i", source, "-f", "s16le"]
    stock = cli(root/"stock/ffmpeg", base, False, ["-f", "s16le", "pipe:1"])
    renamed = []
    for mode, exe in commands.items():
        res = subprocess.run([exe, *args, "-"], capture_output=True, check=True)
        label = "registered-hybrid" if mode == "vive" else "stock-libavcodec"
        assert res.stdout == stock.stdout and f"{label} (mp3float)".encode() in res.stderr
        renamed.append(label)
    exe = commands["vive"]
    for transport in (False, True):
        src = "-" if transport else "file:" + str(source)
        ref = cli(root/"stock/ffmpeg", source, transport, ["-f", "s16le", "pipe:1"])
        dest.write_bytes(b"existing output")
        cmd = ["-v", "error", "-f", "mp3", "-i", src, "-f", "s16le", "file:" + str(dest)]
        result = run_input([exe, "-n", *cmd], source, transport)
        assert result.returncode == 1 and dest.read_bytes() == b"existing output"
        result = run_input([exe, "-y", *cmd], source, transport)
        assert not result.returncode and dest.read_bytes() == ref.stdout
    aliases = []
    for name in ("same-path", "hard-link", "symlink", "stdout"):
        alias = out/("command-" + name)
        alias.unlink(missing_ok=True)
        if name == "hard-link": os.link(source, alias)
        if name == "symlink": alias.symlink_to(source)
        target = source if name == "same-path" else "pipe:1" if name == "stdout" else alias
        if name == "stdout":
            with source.open("ab") as output:
                res = subprocess.run([exe, "-y", *args, target], stdout=output, stderr=subprocess.PIPE)
        else:
            res = subprocess.run([exe, "-y", *args, target], capture_output=True)
        assert res.returncode == 1 and source.read_bytes() == immutable
        aliases.append(name)
    dest.write_bytes(b"unchanged after refusal")
    empty = out/"empty.mp3"
    res = subprocess.run([exe, "-y", "-v", "error", "-f", "mp3", "-i", empty, "-f", "s16le", dest], capture_output=True)
    assert res.returncode == 1 and dest.read_bytes() == b"unchanged after refusal"
    unsupported = (["-f", "mp3", "-i", source, "-f", "wav", dest],
                   ["-f", "mp3", "-c:a", "aac", "-i", source, "-f", "s16le", dest],
                   ["-f", "mp3", "-i", source, "-c:a", "pcm_f32le", "-f", "s16le", dest],
                   ["-f", "s16le", "-i", source, "-f", "mp3", dest],
                   ["-f", "mp3", "-i", source, "-f", "s16le", "pipe:7"])
    for command in unsupported:
        assert subprocess.run([exe, "-y", *command], capture_output=True).returncode == 2
    assert dest.read_bytes() == b"unchanged after refusal"
    return {"mode": "qualified dispatcher with common main.c open_output", "route_labels": renamed,
            "refused_aliases_preserved": aliases, "existing_output": ["refused under -n", "replaced under -y"],
            "invalid_input_preserves_existing_output": True, "unsupported_invocations": len(unsupported)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--registered", type=Path, default=CACHE/"mpaudio-registered")
    p.add_argument("--samples", type=Path, default=CACHE/"mpaudio-registered/samples")
    p.add_argument("--out", type=Path, default=CACHE/"mpaudio-client")
    p.add_argument("--lame", default=ctypes.util.find_library("mp3lame"), help="LAME 3.100 library for the remaining rates and layouts")
    p.add_argument("--report", type=Path)
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = p.parse_args()
    root, out = args.registered.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    bins, commands = compile_clients(root, out, args.cc, args.sanitize)
    samples = corpus(args.samples.resolve())
    if args.lame:
        samples += extra_samples(out, args.lame)
    rows = qualify(root, bins, commands, samples, out)
    result = {"upstream_revision": PIN, "sanitized_client_and_forwarding_exports": args.sanitize,
              "release_ffmpeg_libraries": True, "registered_decoder_imports": registered_imports(root),
              "packet_fields": ["position", "size", "pts", "dts", "duration", "skip", "discard"],
              "frame_fields": ["samples", "channels", "rate", "pts", "dts", "duration"],
              "explicit_decoders": ["mp3", "mp3float"], "default_decoder": "mp3float",
              "raw_output": list(OUTPUTS), "rate_channel_matrix_generated": bool(args.lame), "inputs": rows,
              "controls": controls(root, bins, samples[0], out), "command": command_controls(root, commands, samples[0], out)}
    if args.lame:
        observed = {(r["modes"]["file"]["sample_rate"], r["modes"]["file"]["channels"]) for r in rows}
        assert observed == {(r, c) for r in (8000, 11025, 12000, 16000, 22050, 24000, 32000, 44100, 48000) for c in (1, 2)}
    target = args.report or out/"client.json"
    target.write_text(json.dumps(result, indent=2) + "\n")
    print(target)


if __name__ == "__main__":
    main()
