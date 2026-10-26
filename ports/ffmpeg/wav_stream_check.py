"""Exercise a live FFmpeg WAVE producer and the standalone checked streaming demux."""

import argparse
import ctypes as C
import hashlib
import json
import os
from pathlib import Path
import select
import shlex
import struct
import subprocess
import sys
import tempfile
import threading
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fixtures import format_fields, riff, verify_reference
from flac_output_check import decode as decode_flac, read_before_eof, streaminfo
from reference import CACHE, REVISION


def cli_args(cli, fmt, src="-"):
    return [cli, "-f", "wav", "-i", src, "-f", fmt, "-"]


def mux_args(ffmpeg, channels, rate):
    return [ffmpeg, "-v", "error", "-probesize", "32", "-analyzeduration", "1", "-f", "s16le",
            "-ac", str(channels), "-ar", str(rate), "-i", "pipe:0", "-c:a", "pcm_s16le",
            "-flush_packets", "1", "-f", "wav", "pipe:1"]


def transform(ffmpeg, wave, fmt):
    # The stock WAVE demuxer marks its last short packet from an unknown-length
    # pipe corrupt, including pipes produced by its own muxer. Default decoding
    # still returns every sample. Retain the separate strict result below.
    return subprocess.run([ffmpeg, "-v", "error", "-f", "wav", "-i",
                           "pipe:0", "-f", fmt, "pipe:1"], input=wave, capture_output=True, check=True).stdout


def chunk(tag, data):
    return tag + struct.pack("<I", len(data)) + data + bytes(len(data) & 1)


def pcm(ch, frames):
    return struct.pack("<" + "h" * (ch * frames),
                       *((n * 1931 % 65536) - 32768 for n in range(ch * frames)))


def generated(cli, ffmpeg, flac, tmp):
    rows, strict = [], []
    for ch, rate in ((1, 8000), (2, 96000)):
        samples = pcm(ch, 4137)
        open_wave = subprocess.check_output(mux_args(ffmpeg, ch, rate), input=samples)
        data_at = open_wave.index(b"data")
        assert open_wave[:8] == b"RIFF\xff\xff\xff\xff" and open_wave[data_at+4:data_at+8] == b"\xff" * 4
        assert open_wave[data_at+8:] == samples
        check = subprocess.run([ffmpeg,"-v","error","-xerror","-f","wav","-i","pipe:0",
                                "-f","s16le","pipe:1"],input=open_wave,capture_output=True)
        strict.append(dict(channels=ch, exit=check.returncode, pcm_bytes=len(check.stdout),
                           original_bytes=len(samples), riff_size_u32=0xffffffff,
                           data_size_u32=0xffffffff, data_offset=data_at+8))
        finite = riff([(b"JUNK", b"odd"), (b"fmt ", format_fields(channels=ch,rate=rate)),
                       (b"fact", struct.pack("<I",4137)), (b"data", samples), (b"JUNK", b"after")])
        for label, wire in (("ffmpeg-pipe", open_wave), ("declared-with-pads", finite)):
            stored = tmp / (label + ".wav")
            stored.write_bytes(wire)
            for dest in ("s16le", "alaw", "mulaw", "flac"):
                result = subprocess.check_output(cli_args(cli, dest), input=wire)
                assert subprocess.check_output(cli_args(cli, dest, stored)) == result
                row = dict(source=label, channels=ch, rate=rate, output=dest,
                           frames=4137, output_bytes=len(result))
                if dest == "flac":
                    decode_flac(ffmpeg, flac, result, samples)
                    target = tmp/"seekable.flac"
                    subprocess.run([cli,"-y","-f","wav","-i","-","-f","flac",target],input=wire,check=True)
                    encoded = target.read_bytes()
                    info = streaminfo(encoded)
                    assert info["samples"] == 4137 and info["md5"] == hashlib.md5(samples).hexdigest()
                    decode_flac(ffmpeg,flac,encoded,samples)
                    row["seekable_streaminfo"] = info
                else:
                    assert result == transform(ffmpeg, wire, dest)
                rows.append(row)
    return rows, strict


def live(cli, ffmpeg, flac, dest):
    # Keep the upstream raw-input writer open until the received bytes
    # independently decode as a complete first block of the expected PCM.
    ch, rate, block = 2, 8000, 4096
    samples = pcm(ch, 2 * block)
    source = subprocess.check_output(mux_args(ffmpeg, ch, rate), input=samples)
    first = samples[:block*ch*2]
    if dest == "flac":
        short = subprocess.check_output(mux_args(ffmpeg, ch, rate), input=first)
        first_output = subprocess.check_output(cli_args(cli, dest), input=short)
        decode_flac(ffmpeg, flac, first_output, first)
        expected_size = len(first_output)
    else:
        full = transform(ffmpeg, source, dest)
        expected_size = len(full) // 2
        first_output = full[:expected_size]
    with subprocess.Popen(mux_args(ffmpeg, ch, rate), stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as mux, subprocess.Popen(
            cli_args(cli, dest), stdin=mux.stdout, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0) as dec:
        mux.stdout.close()
        start = time.monotonic_ns()
        writer = threading.Thread(target=mux.stdin.write, args=(samples,))
        writer.start()
        try:
            packet = read_before_eof(dec.stdout.fileno(), expected_size)
            elapsed = time.monotonic_ns() - start
            assert mux.poll() is None and dec.poll() is None and packet == first_output
        finally:
            writer.join(timeout=5)
            mux.stdin.close()
        rest = dec.stdout.read()
        assert mux.wait(timeout=5) == dec.wait(timeout=5) == 0
    if dest == "flac":
        decode_flac(ffmpeg, flac, packet + rest, samples)
    else:
        assert packet + rest == full
    return dict(output=dest, pcm_frames_before_eof=block, bytes_before_eof=expected_size,
                observed_ms_to_first_complete_block=round(elapsed/1e6, 3), final_frames=2*block)


def fragments(cli):
    samples = pcm(2, 3)
    header = b"RIFF" + bytes([255])*4 + b"WAVE" + chunk(b"JUNK", b"odd") + chunk(
        b"fmt ", format_fields(channels=2)) + b"data" + bytes([255])*4
    with subprocess.Popen(cli_args(cli, "s16le"), stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as p:
        for i in range(0, len(header), 3):
            p.stdin.write(header[i:i+3])
        for i in range(0,len(samples),4):
            p.stdin.write(samples[i:i+1])
            assert not select.select([p.stdout], [], [], .02)[0]
            p.stdin.write(samples[i+1:i+4])
            assert read_before_eof(p.stdout.fileno(),4) == samples[i:i+4]
        p.stdin.close()
        assert p.stdout.read() == b"" and p.wait(timeout=5) == 0
    return 3


def boundaries(cli, ffmpeg, flac, tmp):
    fmt = chunk(b"fmt ", format_fields(channels=2))
    samples = pcm(2, 4097)
    def container(body, size=None):
        return b"RIFF" + struct.pack("<I", len(body)+4 if size is None else size) + b"WAVE" + body
    def data(length, payload):
        return b"data" + struct.pack("<I", length) + payload

    odd_meta = chunk(b"JUNK", b"X")
    wave = container(fmt + data(len(samples),samples) + odd_meta)
    # The next owner of this same pipe must recover the entire suffix, even if
    # it was already readable by stdio when Vive read the RIFF header.
    fdr, fdw = os.pipe()
    marker = b"belongs to the next reader"
    with os.fdopen(fdr,"rb",buffering=0) as source, os.fdopen(fdw,"wb",buffering=0) as writer:
        with subprocess.Popen(cli_args(cli,"s16le"),stdin=source,stdout=subprocess.PIPE) as p:
            feed = threading.Thread(target=writer.write,args=(wave+marker,))
            feed.start()
            assert read_before_eof(p.stdout.fileno(),len(samples)) == samples
            assert p.wait(timeout=5) == 0
            feed.join(timeout=5)
            assert read_before_eof(source.fileno(),len(marker)) == marker
    reverse = container(data(len(samples),samples) + odd_meta + fmt)
    assert subprocess.check_output(cli_args(cli,"s16le"),input=reverse) == samples
    # Bound data separately inside an open RIFF. The PCM format's large
    # extension and odd pad must be drained without discarding the next tag.
    long_fmt = chunk(b"fmt ",format_fields(channels=2)+struct.pack("<H",4095)+bytes(4095))
    open_riff = container(long_fmt+data(len(samples),samples)+odd_meta,0xffffffff)
    assert subprocess.check_output(cli_args(cli,"s16le"),input=open_riff) == samples
    empty = subprocess.check_output(mux_args(ffmpeg,2,8000),input=b"")
    assert len(empty) == empty.index(b"data")+8 and empty[-4:] == b"\xff"*4
    empty_outputs = {}
    for dest in ("s16le","alaw","mulaw","flac"):
        out = subprocess.check_output(cli_args(cli,dest),input=empty)
        if dest == "flac":
            decode_flac(ffmpeg,flac,out,b"")
        else:
            assert not out
        empty_outputs[dest] = len(out)

    cases = [
        ("short-riff", b"RIFF", b""),
        ("wrong-form", wave[:8] + b"AVI " + wave[12:], b""),
        ("missing-fmt", container(data(0,b"")), b""),
        ("unknown-before-format", container(data(0xffffffff,b""),0xffffffff), b""),
        ("nondata-sentinel", container(fmt+ b"JUNK"+ b"\xff"*4,0xffffffff), b""),
        ("unknown-data-in-finite-riff", container(fmt+data(0xffffffff,samples)), b""),
        ("declared-size-crosses-riff", container(fmt+data(0xfffffff0,samples)), b""),
        ("short-format-extension", container(chunk(b"fmt ",format_fields()+b"\x16\0")+data(0,b"")), b""),
        ("unaligned-declared-stereo", container(fmt+data(2,b"12")), b""),
        ("short-declared-data", container(fmt+data(len(samples)+8,samples), len(fmt)+8+len(samples)+12), samples),
        ("half-stereo-at-EOF", container(fmt+data(0xffffffff,samples+b"XY"),0xffffffff), samples),
        ("duplicate-data-after-prefix", container(fmt+data(len(samples),samples)+data(4,b"0123")), samples),
        ("truncated-ancillary-at-EOF", wave[:-1], samples),
        ("missing-before-data-pad", container(odd_meta[:-1]+fmt+data(len(samples),samples)), b""),
    ]
    observed = []
    for name, wire, prefix in cases:
        p = subprocess.run(cli_args(cli,"s16le"),input=wire,capture_output=True)
        assert p.returncode > 0 and p.stdout == prefix, (name,p.returncode,len(p.stdout),len(prefix))
        observed.append(dict(case=name, exit=p.returncode, pcm_prefix_bytes=len(prefix)))
    # An ordinary seekable finite RIFF is still transactionally validated on
    # the whole file before any bytes are published, including trailing chunks.
    badfile=tmp/"invalid-finite.wav"
    badfile.write_bytes(wave[:-1])
    p=subprocess.run(cli_args(cli,"s16le",badfile),capture_output=True)
    assert p.returncode > 0 and not p.stdout
    truncated = container(fmt+data(0xffffffff,samples+b"XY"),0xffffffff)
    p = subprocess.run(cli_args(cli,"flac"),input=truncated,capture_output=True)
    assert p.returncode > 0
    decode_flac(ffmpeg,flac,p.stdout,samples[:4096*4])
    return dict(refusals=observed, finite_pipe_unconsumed_bytes=len(marker),
                data_before_format_frames=len(samples)//4, mapped_invalid_prefix=0,
                finite_data_in_open_riff_frames=len(samples)//4, empty_outputs=empty_outputs,
                truncated_flac_published_frames=4096)


def abi(cli, tmp):
    word = C.c_uint64
    lib = tmp/"frames.so"
    subprocess.run(["cc","-shared",cli.parent/"wav_stream_frames.o","-o",lib],check=True)
    frames = C.CDLL(str(lib)).vive_wav_stream_frames
    frames.argtypes = [word]*4 + [C.POINTER(word)]*3
    frames.restype = C.c_bool
    for align,left,held,n in ((33,10,0,1),(4,4,4,0),(2,0,0,1),
                              (4,2,0,3),(4,0xffffffffffffffff,3,0xffffffffffffffff)):
        output = [word(101),word(102),word(103)]
        assert not frames(align,left,held,n,*(C.byref(x) for x in output))
        assert [x.value for x in output] == [101,102,103]
    return 5


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cli",type=Path,required=True)
    p.add_argument("--reference",type=Path,default=CACHE/"vive-media-builtin/stock/ffmpeg")
    p.add_argument("--libflac",type=Path,default=CACHE/"flac-output-libflac/build/src/flac/flac")
    p.add_argument("--report",type=Path)
    p.add_argument("--sanitize",action="store_true",help="rebuild the audio CLI under ASan and UBSan")
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-wav-stream-") as tmp:
        directory = Path(tmp)
        cli = a.cli
        if a.sanitize:
            wrapper = directory/"sanitize-cc"
            wrapper.write_text("#!/bin/sh\nexec " + shlex.quote(os.environ.get("CC","cc")) +
                               ' -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer "$@"\n')
            wrapper.chmod(0o755)
            out = directory/"sanitized"
            subprocess.run([sys.executable,HERE/"build.py","--audio-only","--out",out,"--cc",wrapper],check=True)
            cli = out/"vive-ffmpeg"
        comparisons, strict = generated(cli,a.reference,a.libflac,directory)
        report=dict(ffmpeg=verify_reference(a.reference)[0], revision=REVISION,
                    libflac=subprocess.check_output([a.libflac,"--version"],text=True).strip(),
                    comparisons=comparisons, stock_strict_unknown_length=strict,
                    live=[live(cli,a.reference,a.libflac,d) for d in ("s16le","alaw","mulaw","flac")],
                    fragmented_stereo_frames=fragments(cli), boundaries=boundaries(cli,a.reference,a.libflac,directory),
                    cli_sanitizers=["address","undefined"] if a.sanitize else [],
                    checked_arithmetic_refusals=abi(a.cli,directory))
    if a.report: a.report.write_text(json.dumps(report,indent=2)+"\n")
    print(f"{len(report['comparisons'])} file/pipe comparisons; {len(report['live'])} real pipelines returned 4096 frames before EOF")


if __name__ == "__main__":
    main()
