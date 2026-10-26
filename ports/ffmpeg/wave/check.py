"""Compare checked integer WAVE input/output and sample conversion with pinned FFmpeg 8.1.1."""

import argparse
import ctypes as C
import json
import os
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
PORT = HERE.parent
ROOT = PORT.parents[1]
sys.path.insert(0, str(PORT))
from fixtures import riff
from reference import REVISION

FORMATS = {8: "u8", 16: "s16le", 24: "s24le", 32: "s32le"}
MASKS = [4, 3, 0x0b, 0x107, 0x37, 0x3f, 0x70f, 0x63f]
OPEN = (1 << 64) - 1
GUID = struct.pack("<I", 1) + bytes.fromhex("00 00 10 00 80 00 00 aa 00 38 9b 71")


def run(args, data=None):
    return subprocess.run(args, input=data, capture_output=True, check=True).stdout


def samples(bits, channels, frames, *, valid=None):
    # The first few values hit both signs, zero and the two endpoint samples.
    levels = (-0x80000000, 0x7fffffff, -1, 0, 0x10203040, -0x11223344)
    values = []
    for i in range(channels * frames):
        s32 = levels[i] if i < len(levels) else (i * 0x4da31c79 + 17) & 0xffffffff
        value = (s32 & 0xffffffff) >> (32 - bits)
        if valid:
            value &= ~((1 << (bits - valid)) - 1)
        if bits == 8:
            value ^= 128
        values.append(value.to_bytes(bits // 8, "little"))
    return b"".join(values)


def format_chunk(bits, channels, rate, *, valid=None, mask=0, guid=GUID, extra=b""):
    width = channels * (bits // 8)
    header = struct.pack("<HHIIHH", 65534 if valid is not None else 1, channels, rate,
                         rate * width, width, bits)
    if valid is not None:
        return header + struct.pack("<HHI", 22 + len(extra), valid, mask) + guid + extra
    return header + (struct.pack("<H", len(extra)) + extra if extra else b"")


def compile_functions(native, cc, tmp):
    exports = {"wav": ["wav_demux"], "wav_mux": ["wav_header_bits", "wav_header_layout"],
               "wav_pcm": ["wav_pcm_convert"], "wav_stream": ["wav_stream_extent", "wav_stream_frames"]}
    files = []
    for module, names in exports.items():
        for name in names:
            src = tmp / (name + ".c")
            src.write_bytes(run([native, "export", PORT / (module + ".vive"), name, "vive_" + name]))
            files.append(src)
    base = [cc, "-std=c11", "-I", ROOT / "core/runtime"]
    run([*base, "-O2", "-shared", "-fPIC", *files, "-o", tmp / "wave.so"])
    run([*base, "-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
         *files, HERE / "guards.c", "-o", tmp / "guards"])
    checked = run([tmp / "guards"]).decode().strip()

    lib = C.CDLL(str(tmp / "wave.so"))
    word, ptr, length = C.c_uint64, C.c_void_p, C.c_size_t
    out = C.POINTER(word)
    for name, args in {
        "wav_demux": [ptr, length, ptr, length, out],
        "wav_pcm_convert": [ptr, length, ptr, length, word, word, out],
        "wav_header_bits": [ptr, length, word, word, word, word, word, out],
        "wav_header_layout": [ptr, length, word, word, word, word, word, word, out],
    }.items():
        call = getattr(lib, "vive_" + name)
        call.argtypes, call.restype = args, C.c_bool
    return lib, checked


def demux(lib, wire):
    info = C.create_string_buffer(bytes([0xac]) * 28, 28)
    written = C.c_uint64(999)
    if not lib.vive_wav_demux(wire, len(wire), info, len(info), C.byref(written)):
        assert info.raw == bytes([0xac]) * 28 and written.value == 999
        return None
    assert written.value == 28
    return struct.unpack("<7I", info.raw)


def convert(lib, raw, src, dst):
    result = C.create_string_buffer((len(raw) // (src // 8)) * (dst // 8))
    wrote = C.c_uint64()
    assert lib.vive_wav_pcm_convert(raw, len(raw), result, len(result), src, dst, C.byref(wrote))
    assert wrote.value == len(result)
    return result.raw


def new_header(lib, bits, channels, rate, length, mask=None):
    buf, out = C.create_string_buffer(80), C.c_uint64()
    if mask is None:
        ok = lib.vive_wav_header_bits(buf, len(buf), 1, channels, rate, bits, length, C.byref(out))
    else:
        ok = lib.vive_wav_header_layout(buf, len(buf), 1, channels, rate, bits, mask, length, C.byref(out))
    assert ok
    return buf.raw[:out.value]


def compare_formats(lib, ffmpeg, tmp):
    cases = []
    for bits, fmt in FORMATS.items():
        for ch in range(1,9):
            for hz in ((48000,48001) if ch <= 2 else (44100,)):
                pcm = samples(bits, ch, 9)
                cmd = [ffmpeg, "-v", "error", "-y", "-f", fmt, "-ar", str(hz), "-ac", str(ch),
                       "-i", "pipe:0", "-c:a", "pcm_" + fmt, "-bitexact", "-f", "wav"]
                target = tmp / "test.wav"
                run([*cmd, target], pcm)
                finite = target.read_bytes()
                assert new_header(lib,bits,ch,hz,len(pcm)) + pcm + bytes(len(pcm) & 1) == finite
                assert new_header(lib,bits,ch,hz,OPEN) + pcm == run([*cmd,"pipe:1"], pcm)
                expected_mask = MASKS[ch-1] if bits > 16 or hz > 48000 or ch > 2 else 0
                offset = len(finite) - len(pcm) - (len(pcm) & 1)
                assert demux(lib, finite) == (1, ch, hz, ch*(bits//8), offset, len(pcm), expected_mask)
                for dst, outfmt in FORMATS.items():
                    oracle = run([ffmpeg,"-v","error","-i",target,"-f",outfmt,"pipe:1"])
                    assert convert(lib,pcm,bits,dst) == oracle, (bits,dst,ch,hz)
                cases.append(dict(bits=bits, channels=ch, rate=hz, header_bytes=offset, mask=expected_mask))
    return cases


def check_empty(lib, ffmpeg, tmp):
    widths = (8,24,32)
    for bits in widths:
        fmt = FORMATS[bits]
        args = [ffmpeg,"-v","error","-y","-f",fmt,"-ar","48000","-ac","1","-i","-",
                "-c:a","pcm_"+fmt,"-bitexact","-f","wav"]
        target = tmp / "empty.wav"
        run([*args,target],b"")
        finite = target.read_bytes()
        assert new_header(lib,bits,1,48000,0) == finite
        assert new_header(lib,bits,1,48000,OPEN) == run([*args,"-"],b"")
        assert demux(lib,finite)[5] == 0
    return list(widths)


def check_extensions(lib, ffmpeg):
    ok = []
    for bits, valid, ch, mask in ((8,0,1,0), (8,6,1,4), (16,12,2,3),
                                 (24,20,2,0xc), (32,28,3,7), (32,32,8,0x63f)):
        raw = samples(bits, ch, 5, valid=valid or None)
        fmt = format_chunk(bits,ch,48000,valid=valid,mask=mask)
        source = riff([(b"JUNK",b"odd"),(b"fmt ",fmt),(b"data",raw),(b"TAIL",b"x")])
        fields = demux(lib, source)
        assert fields and fields[-1] == mask and source[fields[4]:fields[4]+fields[5]] == raw
        assert convert(lib,raw,bits,32) == run([ffmpeg,"-v","error","-f","wav","-i","-","-f","s32le","-"],source)
        ok.append(dict(storage_bits=bits, valid_bits=valid, channels=ch, mask=mask))

    # A short legacy WAVEFORMAT describes unsigned 8-bit data.
    legacy = riff([(b"fmt ",format_chunk(8,1,8000)[:14]),(b"data",b"\x00\x80\xff")])
    assert demux(lib,legacy) == (1,1,8000,1,42,3,0)
    rejected = {
        "valid beyond container": format_chunk(24,1,8000,valid=25),
        "packed 16 in 24 selects different sample width": format_chunk(24,1,8000,valid=16),
        "Cool Edit float 24 in 32": format_chunk(32,1,8000,valid=24),
        "Cool Edit float marker": format_chunk(32,1,8000,extra=b"\x01\0"),
        "extensible Cool Edit float marker": format_chunk(32,1,8000,valid=32,extra=b"\x01\0"),
        "speaker mask count": format_chunk(24,2,8000,valid=24,mask=4),
        "unknown subtype": format_chunk(24,1,8000,valid=24,guid=GUID[:-1]+b"x"),
        "float GUID": format_chunk(32,1,8000,valid=32,guid=bytes([3])+GUID[1:]),
        "unsupported integer bits": format_chunk(40,1,8000),
        "ninth channel": format_chunk(24,9,8000),
    }
    for label, fmt in rejected.items():
        assert demux(lib,riff([(b"fmt ",fmt),(b"data",bytes(36))])) is None, label
    bads = {
        "partial packed stereo pair":riff([(b"fmt ",format_chunk(24,2,8000)),(b"data",bytes(9))]),
        "bad byte rate":riff([(b"fmt ",struct.pack("<HHIIHH",1,2,8000,32000,6,24)),(b"data",bytes(6))]),
        "bad block align":riff([(b"fmt ",struct.pack("<HHIIHH",1,2,8000,48000,4,24)),(b"data",bytes(6))]),
        "missing odd mono pad":riff([(b"fmt ",format_chunk(24,1,8000)),(b"data",bytes(3))])[:-1],
    }
    for label, wire in bads.items():
        assert demux(lib, wire) is None, label
    # Reserved speaker positions still select EXT but the stock mux cannot
    # encode them into its standard WAVE speaker mask.
    reserved = format_chunk(16,1,8000,valid=16,mask=0x40000)
    incoming = riff([(b"fmt ",reserved),(b"data",bytes(4))])
    stock = run([ffmpeg,"-v","error","-i","-","-c:a","pcm_s16le","-bitexact","-f","wav","-"],incoming)
    assert stock == new_header(lib,16,1,8000,OPEN,mask=0x40000) + bytes(4)
    assert int.from_bytes(stock[40:44],"little") == 0
    return {"accepted":ok, "legacy_fmt14":True, "reserved_speaker_output_mask":0,
            "refused":list(rejected)+list(bads)}


def check_cli(lib, cli, ffmpeg, tmp):
    import select

    cases = []
    for bits in (8,24,32):
        fmt = FORMATS[bits]
        for ch in (1,2,6):
            rate = 48000
            pcm = samples(bits,ch,4103)
            source = tmp / "audio.raw"
            target = tmp / "cli.wav"
            source.write_bytes(pcm)
            for name, src in (("file",source),("pipe","-")):
                cmd = [cli,"-y","-f",fmt,"-ac",str(ch),"-ar",str(rate),"-i",src,"-c:a","pcm_"+fmt,"-f","wav"]
                data = pcm if name == "pipe" else None
                run([*cmd,target],data)
                finite, stream = target.read_bytes(),run([*cmd,"-"],data)
                assert finite == new_header(lib,bits,ch,rate,len(pcm))+pcm+bytes(len(pcm)&1), (fmt,ch,name,"finite")
                assert stream == new_header(lib,bits,ch,rate,OPEN)+pcm, (fmt,ch,name,"open")
                for label, wave in (("file",finite),("unknown",stream)):
                    assert run([cli,"-f","wav","-i","-","-f","s32le","-"],wave) == convert(lib,pcm,bits,32)
                    target.write_bytes(wave)
                    assert run([cli,"-f","wav","-i",target,"-f",fmt,"-"]) == pcm
                cases.append(dict(format=fmt, channels=ch, raw_input=name, frames=4103))

    # The raw filter needs 18 bytes for one complete six-channel S24 frame.
    frame = samples(24,6,1)
    header = new_header(lib,24,6,48000,OPEN)
    args = [cli,"-f","wav","-i","-","-f","s24le","-"]
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0) as p:
        p.stdin.write(header+frame[:-1])
        assert not select.select([p.stdout], [], [], .05)[0]
        p.stdin.write(frame[-1:])
        assert select.select([p.stdout],[],[],5)[0] and p.stdout.read(len(frame)) == frame
        p.stdin.write(frame+b"\x12")
        p.stdin.close()
        p.stdin = None
        tail, partial_stderr = p.communicate(timeout=5)
        partial_status = p.returncode
        assert tail == frame
        expected_error = b"invalid or unsupported input, or media I/O failed\n"
        assert partial_status == 1 and partial_stderr == expected_error, (partial_status, partial_stderr)

    # A raw-to-WAVE pipe emits its open header before any input samples,
    # then withholds a split interleaved frame until its last byte arrives.
    raw_args = [cli,"-f","s24le","-ac","6","-ar","48000","-i","-","-c:a","pcm_s24le","-f","wav","-"]
    with subprocess.Popen(raw_args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0) as p:
        assert select.select([p.stdout],[],[],5)[0] and p.stdout.read(len(header)) == header
        p.stdin.write(frame[:-1])
        assert not select.select([p.stdout],[],[],.05)[0]
        p.stdin.write(frame[-1:])
        assert select.select([p.stdout],[],[],5)[0] and p.stdout.read(len(frame)) == frame
        p.stdin.close()
        assert p.stdout.read() == b"" and p.wait(timeout=5) == 0

    # An explicit nondefault input layout survives a streaming WAV-to-WAV conversion.
    pcm = samples(24,3,11)
    custom = new_header(lib,24,3,48000,OPEN,mask=7) + pcm
    target = tmp / "custom.wav"
    run([cli,"-y","-f","wav","-i","-","-c:a","pcm_s24le","-f","wav",target],custom)
    oracle = tmp / "custom-stock.wav"
    run([ffmpeg,"-y","-v","error","-f","wav","-i","-","-c:a","pcm_s24le","-bitexact","-f","wav",oracle],custom)
    assert target.read_bytes() == oracle.read_bytes() and demux(lib,target.read_bytes())[-1] == 7
    return {"source_matrix":cases,"six_channel_partial_eof":{"published_bytes":2*len(frame),"refused_tail":1,
                                                               "exit_status":partial_status,"stderr":partial_stderr.decode()},
            "raw_to_open_wave":{"header_before_input":len(header),"frame_before_eof":len(frame)},
            "repacked_pipe_mask":7}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-c",type=Path,default=ROOT / "core/.lake/build/bin/nativeC")
    parser.add_argument("--reference",type=Path,required=True)
    parser.add_argument("--compiler-revision",help="source revision of the supplied nativeC, when known")
    parser.add_argument("--cli",type=Path,help="also exercise the combined standalone file/pipe command")
    parser.add_argument("--sanitized-cli",type=Path,help="also replay against a fully ASan/UBSan-instrumented command")
    parser.add_argument("--cc",default=os.environ.get("CC","cc"))
    parser.add_argument("--report",type=Path)
    args = parser.parse_args()
    ffmpeg = args.reference.resolve()
    banner = run([ffmpeg,"-version"]).decode().splitlines()[0]
    assert banner.startswith("ffmpeg version 8.1.1 ")
    with tempfile.TemporaryDirectory(prefix="vive-wave-integer-") as work:
        tmp = Path(work)
        lib, guards = compile_functions(args.native_c.resolve(), args.cc, tmp)
        cases = compare_formats(lib,ffmpeg,tmp)
        empty = check_empty(lib,ffmpeg,tmp)
        report = {"host":f"{platform.system()} {platform.machine()}","ffmpeg":banner,"reference_revision":REVISION,
                  "compiler":run([args.cc,"--version"]).decode().splitlines()[0],"sanitized_native":guards,
                  "formats":cases,"empty_bits":empty,"stock_file_and_pipe_matches":2*(len(cases)+len(empty)),"stock_pcm_conversions":4*len(cases),
                  "extensions":check_extensions(lib,ffmpeg)}
        if args.compiler_revision:
            report["checked_compiler_revision"] = args.compiler_revision
        if args.cli:
            report["cli"] = check_cli(lib,args.cli.resolve(),ffmpeg,tmp)
        if args.sanitized_cli:
            sanitized = args.sanitized_cli.resolve()
            symbols = run(["nm","-g",sanitized])
            assert b"__asan_init" in symbols and b"__ubsan_handle" in symbols
            report["sanitized_cli"] = check_cli(lib,sanitized,ffmpeg,tmp)
    if args.report:
        args.report.write_text(json.dumps(report,indent=2)+"\n")
    print(f"{report['stock_file_and_pipe_matches']} exact seekable/pipe WAVE outputs, {report['stock_pcm_conversions']} "
          f"sample conversions, {len(report['extensions']['refused'])} format refusals, {guards}")
    for arm in ("cli","sanitized_cli"):
        if arm in report:
            print(f"{arm}: {len(report[arm]['source_matrix'])} file/pipe cohorts, live partial frames and layout passed")


if __name__ == "__main__":
    main()
