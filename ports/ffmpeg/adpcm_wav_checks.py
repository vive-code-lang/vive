"""Exercise the checked IMA WAVE demux boundary and FFmpeg's final-block behavior."""

import argparse
import ctypes as C
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

PORT = Path(__file__).resolve().parent
sys.path.insert(0, str(PORT))
from fixtures import REFERENCE, chunks, execute, riff

CORE = PORT.parents[1] / "core"


def load_demux(native_c, directory, cc):
    code = directory / "wav_demux.c"
    with code.open("w") as out:
        subprocess.run([native_c, "export", PORT / "wav.vive", "wav_demux", "vive_wav_demux"],
                       stdout=out, check=True)
    binary = directory / "demux.so"
    subprocess.run([cc, "-std=c11", "-O2", "-shared", "-fPIC", "-I", CORE / "runtime",
                    code, "-o", binary], check=True)
    entry = C.CDLL(str(binary)).vive_wav_demux
    entry.restype = C.c_bool
    entry.argtypes = [C.c_void_p, C.c_size_t, C.c_void_p, C.c_size_t, C.POINTER(C.c_uint64)]
    return entry


def metadata(entry, wav):
    src = C.create_string_buffer(wav)
    info = C.create_string_buffer(b"\xa5" * 32, 32)
    count = C.c_uint64(0xDEADBEEF)
    # Request the six-field layout. A 28-byte destination also receives the channel mask.
    ok = entry(src, len(wav), info, 24, C.byref(count))
    if not ok:
        assert info.raw == b"\xa5" * 32 and count.value == 0xDEADBEEF
        return None
    assert count.value == 24 and info.raw[24:] == b"\xa5" * 8
    return struct.unpack_from("<6I", info.raw)


def check_ima_demux(reference, native_c, directory, cc="cc", vive=None):
    entry = load_demux(native_c, directory, cc)
    file = directory / "ima.wav"

    def decode(wav):
        file.write_bytes(wav)
        return execute([str(reference), "-nostdin", "-loglevel", "error", "-xerror", "-i",
                        str(file), "-f", "s16le", "-c:a", "pcm_s16le", "pipe:1"])

    def check(wav, ch, align):
        tag, channels, hz, block, offset, size = metadata(entry, wav)
        assert (tag, channels, hz, block) == (17, ch, 8000, align)
        data = dict(chunks(wav))[b"data"]
        assert size == len(data) and wav[offset:offset + size] == data
        if vive:
            assert execute([str(vive), "-f", "wav", "-i", "-", "-f", "s16le", "-"], wav) == decode(wav)

    for ch in (1, 2):
        # FFmpeg pads a short input to a whole codec block but records its true
        # duration in fact. Removing or changing fact must not trim decoded PCM.
        pcm = struct.pack("<" + "h" * (19 * ch), *range(19 * ch))
        execute([str(reference), "-y", "-nostdin", "-loglevel", "error", "-f", "s16le",
                 "-ar", "8000", "-ac", str(ch), "-i", "pipe:0", "-c:a", "adpcm_ima_wav",
                 "-block_size", "32", "-bitexact", "-f", "wav", str(file)], pcm)
        pinned = file.read_bytes()
        parts = dict(chunks(pinned))
        assert parts[b"fact"] == struct.pack("<I", 19) and len(parts[b"data"]) == 32
        reference_pcm = decode(pinned)
        assert len(reference_pcm) == 2 * ch * (1 + (32 - 4 * ch) * 2 // ch)
        for fact in (None, 0, 3, 1024):
            records = [(b"fmt ", parts[b"fmt "]), (b"data", parts[b"data"])]
            if fact is not None:
                records.insert(1, (b"fact", struct.pack("<I", fact)))
            wav = riff(records)
            check(wav, ch, 32)
            assert decode(wav) == reference_pcm

        # Non-power-of-two block sizes are legal. A final block can consist of
        # just its predictors or also complete four-byte groups from each channel.
        group = 4 * ch
        align = 3 * group
        fmt = struct.pack("<HHIIHHHH", 17, ch, 8000, 0, align, 4, 2, 17)
        for tail, tail_frames in ((0, 0), (group, 1), (2 * group, 9)):
            data = bytes(align + tail)
            wav = riff([(b"fmt ", fmt), (b"data", data)])
            check(wav, ch, align)
            assert len(decode(wav)) == 2 * ch * (17 + tail_frames)
        check(riff([(b"fmt ", fmt), (b"data", b"")]), ch, align)

        def reject(format_chunk, data):
            assert metadata(entry, riff([(b"fmt ", format_chunk), (b"data", data)])) is None

        reject(fmt[:16], bytes(align))  # no samplesPerBlock
        reject(fmt[:16] + struct.pack("<H", 3) + fmt[18:], bytes(align))
        reject(fmt[:18] + struct.pack("<H", 16), bytes(align))
        reject(fmt[:14] + struct.pack("<H", 3) + fmt[16:], bytes(align))
        reject(fmt[:12] + struct.pack("<H", align - 1) + fmt[14:], bytes(align))
        reject(fmt, bytes(group - 1))
        reject(fmt, bytes(align + group + 1))
    return "IMA WAV: mono/stereo pinned blocks, fact-independent PCM, partial tails and unchanged failure outputs"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", type=Path, default=REFERENCE)
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--vive", type=Path, help="also compare standalone PCM from stdin against FFmpeg")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-ima-wav-") as tmp:
        print(check_ima_demux(args.reference.resolve(), args.native_c.resolve(), Path(tmp), args.cc, args.vive))
