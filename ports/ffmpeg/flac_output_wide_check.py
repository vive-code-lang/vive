"""Check wide FLAC output against signed PCM, Python MD5, Xiph and FFmpeg."""
import hashlib
import ctypes as C
import random
import struct
import subprocess

from flac_output_check import (BLOCK, HERE, checked, command, packet_rows, read_before_eof,
                               streaminfo, wav)
from flac_precision_check import riff_audio

RAW_MASK = (4, 3, 0xb, 0x107, 0x37, 0x3f, 0x70f, 0x63f)
FLAC_MASK = (4, 3, 7, 0x33, 0x607, 0x60f, 0x70f, 0x63f)
RAW = {8: "u8", 16: "s16le", 24: "s24le", 32: "s32le"}


def source(bits, channels, samples):
    # Distinct channel signals, full-width noise, and signed extrema. Lower
    # bytes remain significant even in an S32 sample, which catches narrowing.
    half = 1 << (bits - 1)
    rng = random.Random(bits * 19 + channels)
    edges = [-half, half - 1, 0, -1, 1, -half + 1, half - 2]
    values = [edges[(i + c) % len(edges)] if i % 13 < len(edges) else rng.randrange(-half, half)
              for i in range(samples) for c in range(channels)]
    signed = b"".join(x.to_bytes(bits // 8, "little", signed=True) for x in values)
    s32 = b"".join((x << (32 - bits)).to_bytes(4, "little", signed=True) for x in values)
    raw = bytes(x ^ 128 for x in signed) if bits == 8 else signed
    return raw, signed, s32


def metadata(stream, channels, layout):
    native = layout == FLAC_MASK[channels - 1]
    if native:
        assert stream[4] == 0x80
        return 42
    assert stream[4] == 0 and stream[42] == 0x84
    end = 46 + int.from_bytes(stream[43:46], "big")
    body = stream[46:end]
    vendor_len, = struct.unpack_from("<I", body)
    count, length = struct.unpack_from("<II", body, 4 + vendor_len)
    expected = f"WAVEFORMATEXTENSIBLE_CHANNEL_MASK=0x{layout:x}".encode()
    assert count == 1 and length == len(expected) and body[12+vendor_len:] == expected
    return end


def xiph(flac, stream):
    return checked([flac, "--totally-silent", "--decode", "--stdout", "--force-raw-format",
                    "--endian=little", "--sign=signed", "-"], input=stream)


def verify_file(ffmpeg, ffprobe, flac, file, signed, s32, bits, channels, rate, samples, layout):
    info = streaminfo(file)
    assert (info["rate"], info["bits"], info["channels"], info["samples"]) == (rate, bits, channels, samples)
    assert info["min_block"] == info["max_block"] == BLOCK
    assert info["md5"] == hashlib.md5(signed).hexdigest()
    packets = packet_rows(ffprobe, file)
    sizes = [s for _, _, s, _ in packets]
    assert (info["min_bytes"], info["max_bytes"]) == (min(sizes, default=0), max(sizes, default=0))
    pos = metadata(file, channels, layout)
    first = pos
    for i, (pts, duration, size, offset) in enumerate(packets):
        assert pts == i * BLOCK and duration == min(samples - pts, BLOCK) and offset == pos
        pos += size
    assert len(packets) == (samples + BLOCK - 1) // BLOCK and pos == len(file)
    assert xiph(flac, file) == signed
    if samples:
        wave = checked([ffmpeg, "-v", "error", "-xerror", "-f", "flac", "-i", "pipe:0",
                        "-c:a", "pcm_s32le", "-f", "wav", "pipe:1"], input=file)
        assert riff_audio(wave) == (32, layout, s32), (bits, channels, hex(layout))
    return first, sizes


def wide_matrix(cli, ffmpeg, ffprobe, flac, temp):
    cases = [(bits, ch, 65 + ch, None) for bits in RAW for ch in range(1, 9)]
    cases += [(bits, 8, 0, None) for bits in RAW]
    cases += [(8, 1, 1, 0x20000), (16, 2, 17, 0x18000), (24, 4, BLOCK + 1, 0x33),
              (24, 3, BLOCK * 2 + 1, 0x103), (32, 8, BLOCK + 7, 0x63f)]
    rows = []
    for bits, ch, n, mask in cases:
        layout = RAW_MASK[ch - 1] if mask is None else mask
        rate = 12347 if n > BLOCK else 48000
        raw, signed, s32 = source(bits, ch, n)
        wave = wav(raw, ch, rate, bits, mask)
        dest = temp / "wide.flac"
        # A regular WAVE and a WAVE pipe must preserve speaker positions.
        inp = temp / "wide.wav"
        inp.write_bytes(wave)
        checked(command(cli, 1, 8000, inp, dest, "wav"))
        file = dest.read_bytes()
        first, sizes = verify_file(ffmpeg, ffprobe, flac, file, signed, s32, bits, ch, rate, n, layout)
        checked(command(cli, 1, 8000, "-", dest, "wav"), input=wave)
        assert dest.read_bytes() == file
        if mask is None:
            checked(command(cli, ch, rate, "-", dest, RAW[bits]), input=raw)
            assert dest.read_bytes() == file
            if bits == 24:
                be = b"".join(raw[i:i+3][::-1] for i in range(0, len(raw), 3))
                checked(command(cli, ch, rate, "-", dest, "s24be"), input=be)
                assert dest.read_bytes() == file
        stream = checked(command(cli, 1, 8000, "-", "-", "wav"), input=wave)
        live = streaminfo(stream)
        assert (live["bits"], live["channels"], live["rate"]) == (bits, ch, rate)
        assert (live["samples"], live["min_bytes"], live["max_bytes"], live["md5"]) == (0, 0, 0, "00"*16)
        assert metadata(stream, ch, layout) == first and stream[42:] == file[42:]
        assert xiph(flac, stream) == signed
        assert checked([cli, "-f", "flac", "-i", "-", "-f", RAW[bits], "-"], input=file) == raw
        if n > BLOCK:
            seek_from = BLOCK - 1
            seek_to = min(seek_from + 17, n)
            sought = checked([flac, "--totally-silent", "-d", "--stdout", "--force-raw-format",
                              "--endian=little", "--sign=signed", f"--skip={seek_from}", f"--until={seek_to}", dest])
            stride = ch * (bits // 8)
            assert sought == signed[seek_from*stride:seek_to*stride]
        rows.append({"bits": bits, "channels": ch, "samples": n, "mask": hex(layout),
                     "metadata_bytes": first, "frame_bytes": sizes, "md5": streaminfo(file)["md5"]})
    return rows


def wide_errors(cli, temp):
    refused = []
    for bits, fmt in RAW.items():
        for cut in {1, bits // 8}:
            raw = bytes(3 * (bits // 8) - cut)
            r = subprocess.run(command(cli, 3, 48000, "-", "-", fmt), input=raw, capture_output=True)
            assert r.returncode and len(r.stdout) == metadata(r.stdout, 3, RAW_MASK[2])
            refused.append([fmt, len(raw)])
    p = subprocess.run(command(cli, 1, 8000, "-", "-", "wav"),
                       input=wav(bytes(4), 1, 48000, 32, 0x40000), capture_output=True)
    assert p.returncode and not p.stdout
    raw, _, _ = source(24, 3, BLOCK + 1)
    appending = temp / "append.flac"
    prefix = b"prefix\0"
    appending.write_bytes(prefix)
    with appending.open("ab") as out:
        subprocess.run(command(cli, 3, 48000, "-", "-", "s24le"), input=raw, stdout=out, check=True)
    assert appending.read_bytes() == prefix + checked(command(cli, 3, 48000, "-", "-", "s24le"), input=raw)
    return {"incomplete_frames": refused, "reserved_mask_refused": True, "append_matches_pipe": True}


def wide_live(cli, ffmpeg, ffprobe, flac, temp):
    ch, bits, rate = 3, 24, 48000
    raw, signed, s32 = source(bits, ch, BLOCK + 13)
    be = b"".join(raw[i:i+3][::-1] for i in range(0, len(raw), 3))
    dest = temp / "wide-live.flac"
    checked(command(cli, ch, rate, "-", dest, "s24be"), input=be)
    file = dest.read_bytes()
    first, sizes = verify_file(ffmpeg, ffprobe, flac, file, signed, s32, bits, ch, rate, BLOCK+13, RAW_MASK[ch-1])
    split = BLOCK * ch * (bits // 8)
    wave = wav(b"", ch, rate, bits, RAW_MASK[ch-1])
    data = wave.index(b"data")
    open_wave = wave[:4] + b"\xff"*4 + wave[8:data+4] + b"\xff"*4
    for fmt, prefix, pcm in [("s24be", b"", be), ("wav", open_wave, raw)]:
        with subprocess.Popen(command(cli, ch, rate, "-", "-", fmt), stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, bufsize=0) as proc:
            try:
                assert proc.stdin.write(prefix) == len(prefix)
                head = read_before_eof(proc.stdout.fileno(), first)
                assert metadata(head, ch, RAW_MASK[ch-1]) == first and proc.poll() is None
                assert proc.stdin.write(pcm[:split]) == split
                block = read_before_eof(proc.stdout.fileno(), sizes[0])
                assert proc.poll() is None and xiph(flac, head+block) == signed[:split]
                assert proc.stdin.write(pcm[split:]) == len(pcm) - split
                proc.stdin.close()
                tail = proc.stdout.read()
                assert proc.wait(timeout=8) == 0, proc.stderr.read()
                assert xiph(flac, head+block+tail) == signed
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
    return {"bits": bits, "channels": ch, "metadata_before_input": first,
            "first_frame_before_eof": len(block), "final_samples": BLOCK + 13, "input_formats": ["s24be", "wav"]}


def pcm_guards(cli, temp, cc):
    lib = temp / "flac-pcm.so"
    checked([cc, "-shared", cli.parent / "flac_output_pcm.o", "-o", lib])
    transform = C.CDLL(str(lib)).vive_flac_output_pcm
    word = C.c_uint64
    transform.argtypes, transform.restype = [C.c_void_p, C.c_size_t, word, C.POINTER(word)], C.c_bool
    cases = [(8, bytes(range(256)), bytes(i ^ 128 for i in range(256))),
             (24, bytes(range(18)), b"".join(bytes(range(i,i+3))[::-1] for i in range(0,18,3))),
             (8, b"", b""), (24, b"", b""), (16, b"1234", None), (24, b"1234", None)]
    for bits, raw, expected in cases:
        storage = C.create_string_buffer(b"\xa5" + raw + b"\x9a")
        size = word(0xb6a955)
        ok = transform(C.byref(storage, 1), len(raw), bits, C.byref(size))
        assert bytes(storage) == b"\xa5" + (raw if expected is None else expected) + b"\x9a\0"
        assert ok == (expected is not None) and size.value == (0xb6a955 if expected is None else len(raw))
    return len(cases)


def owner_allocation(cli, temp, cc, flac):
    # The generated programs use VV_CALLOC for Vive owners. Deny every
    # attempt in these translation units while normal FILE buffering runs.
    hook = temp / "flac-alloc.h"
    hook.write_text("#include <stddef.h>\nvoid *deny_owner(size_t, size_t);\n#define VV_CALLOC deny_owner\n")
    driver = temp / "flac-alloc.c"
    driver.write_text(r'''
#include "flac_output.h"
#include "media.h"
#include <stdlib.h>
static unsigned calls;
void *deny_owner(size_t n, size_t size) { ++calls; return NULL; }
bool write_bytes(FILE *out, const void *p, size_t n) { return fwrite(p,1,n,out) == n; }
int main(int argc, char **argv) {
    if (argc != 4) return 1;
    FILE *output = fopen(argv[3], "wb");
    if (!output) return 1;
    unsigned format = atoi(argv[1]) == 8 ? U8 : S32LE;
    bool ok = flac_output(stdin, output, format, atoi(argv[2]), 48000, 0, NULL);
    return fclose(output) || !ok || calls;
}
''')
    entries = ("flac_output_pcm", "flac_output_header", "flac_encode_frame_bits",
               "md5_init", "md5_update", "md5_final")
    exe = temp / "flac-alloc"
    checked([cc, "-std=c11", "-O2", "-I", HERE, "-I", HERE.parents[1]/"core/runtime",
             "-include", hook, driver, HERE/"flac_output.c", *[cli.parent / (e+".c") for e in entries],
             "-o", exe])
    out = temp / "flac-alloc.flac"
    for bits, ch, n in [(8, 3, 0), (8, 3, BLOCK + 1), (32, 8, BLOCK + 7)]:
        raw, signed, _ = source(bits, ch, n)
        checked([exe, str(bits), str(ch), out], input=raw)
        assert xiph(flac, out.read_bytes()) == signed
    return {"regular_files": 3, "vive_owner_allocation_attempts": 0}
