"""Check incremental FLAC frame boundaries and live decoding against public FFmpeg packets and Xiph."""
import argparse
import ctypes as C
from dataclasses import dataclass
import itertools
import json
import os
from pathlib import Path
import shlex
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / "upstream"))
from flac_check import SENTINEL, WORD, crc, footer, raw_frame, stream_for
from flac_encode_check import packet_api
from flac_encode_precision_check import signal
from flac_output_check import read_before_eof
from flac_precision_check import DEPTH_CODE, MASKS, RATE, authored, commented, riff_audio, sample_bytes
from flac_subframe_check import Bits, FIXED, predictive
from flac_upstream_check import api as decode_api, batch, observed
from fixtures import verify_reference
from reference import REVISION


@dataclass
class Clip:
    name: str
    stream: bytes
    packets: list
    pcm: bytes
    channels: int
    bits: int
    block: int

    @property
    def format(self):
        return "s16" if self.bits <= 16 else "s32"

    @property
    def head(self):
        return self.stream[:len(self.stream) - sum(map(len, self.packets))]


def stream(packets, block, channels, bits, declared):
    head = bytearray(stream_for(b"", block, channels, RATE, bits))
    props = int.from_bytes(head[18:26], "big")
    head[18:26] = ((props & ~((1 << 36) - 1)) | declared).to_bytes(8, "big")
    return bytes(head) + b"".join(packets)


def clips():
    cases = []
    for mode in range(11):
        channels = mode + 1 if mode < 8 else 2
        bits = (8, 12, 16, 20, 24, 32)[mode % 6] if mode < 8 else 32
        data, planes = authored(bits, channels, mode, DEPTH_CODE[bits])
        cases.append(Clip(f"assignment-{mode}", data, [data[42:]], sample_bytes(planes, bits, 2 if bits <= 16 else 4),
                          channels, bits, 18))
    n = 64
    inner, _ = raw_frame(0, 16, [[-1437]])
    plain, _ = raw_frame(0, n, [[0] * n])
    prefix = b"\x01\x23" * 8
    fake_at = 8 + len(prefix) + 2
    payload = prefix + crc(plain[:8] + prefix, 16, 0x8005).to_bytes(2, "big") + inner
    payload = (payload + b"\xff\xf8" * n)[:2*n]
    samples = [v for v, in struct.iter_unpack(">h", payload)]
    packet, _ = raw_frame(0, n, [samples])
    assert packet[8:8 + n*2] == payload and packet[fake_at:fake_at + len(inner)] == inner
    assert crc(packet[:fake_at], 16, 0x8005) == 0
    cases.append(Clip("nested-valid-sync", stream([packet], n, 1, 16, n), [packet],
                      sample_bytes([samples], 16, 2), 1, 16, n))
    for name, method, params, order, fixed in (
            ("rice4-unary", 0, (0,), 0, True),
            ("rice4-escape", 0, ((9,), 3, (9,), 2), 2, True),
            ("rice5-lpc", 1, (16, (9,), 18, (9,)), 2, False),
            ("rice-zero-width", 0, ((0,), (0,)), 0, True)):
        values = [0] * n if name == "rice-zero-width" else [(i*17 % 73)-36 for i in range(n)]
        if name == "rice4-unary":
            values[20] = 1093
        writer = Bits()
        predictive(writer, values, 16, FIXED[order], fixed=fixed, method=method, params=params)
        pkt = footer(plain[:7] + writer.packet())
        cases.append(Clip(name, stream([pkt], n, 1, 16, n), [pkt], sample_bytes([values],16,2), 1,16,n))
    writer = Bits()
    writer.head(1, 7)
    values = [(i*19 % 191)-95 for i in range(n)]
    for value in values:
        writer.put(value, 9)
    pkt = footer(plain[:7] + writer.packet())
    cases.append(Clip("wasted-verbatim", stream([pkt], n, 1, 16, n), [pkt],
                      sample_bytes([[v << 7 for v in values]], 16, 2), 1,16,n))
    # A two-byte block-size field, explicit 16-bit sample rate, inherited sample
    # depth and a multibyte UTF-8 sample number all precede the header CRC.
    packets = []
    samples = []
    for number, value in ((b"\0", -317), (b"\xc4\x81", 505)):
        pkt, _ = raw_frame(0, 257, [[value]], 16, 0)
        header = b"\xff\xf9\x7d\0" + number + struct.pack(">HH", 256, RATE)
        packets.append(footer(header + bytes([crc(header,8,7)]) + pkt[8:-2]))
        samples.extend([value] * 257)
    cases.append(Clip("variable-sample-number", stream(packets,257,1,16,514), packets,
                      sample_bytes([samples],16,2), 1,16,257))
    return cases


def registered_clients(builds, out, cc):
    clients = {}
    probe = out / "encoder-refusal.o"
    subprocess.run([cc,"-std=c11","-O2","-c",HERE/"upstream/flac_encode_refusal.c","-o",probe],check=True)
    for name, build, source in (("stock", "stock", "flac_encode_api.c"), ("vive", "vive", "flac_encode_api.c"),
                                ("probe", "vive", "flac_encode_api.c"),
                                ("decoder", "stock", "flac_api.c")):
        base = builds / build
        if name in ("stock", "vive"):
            verify_reference(base/"ffmpeg")
            symbols = subprocess.check_output(["nm","-u",base/"libavcodec/flacenc.o"],text=True)
            assert all((s in symbols) == (name == "vive") for s in ("vive_flac_encode_frame_bits","vive_flac_encode_frame_mode"))
        config = dict(line.split("=", 1) for line in (base / "ffbuild/config.mak").read_text().splitlines()
                      if "=" in line and not line.startswith("#"))
        libs = [flag for lib in ("avcodec", "avutil") for flag in shlex.split(config["EXTRALIBS-" + lib])]
        if name == "probe":
            libs.insert(libs.index("-lvive_flac_encode"), probe)
        exe = out / ("registered-" + name)
        subprocess.run([cc, "-std=c11", "-O2", "-DSTOCK_PADDING=1", "-I", base, "-I", (base/"src").resolve(),
                        HERE/"upstream"/source, base/"libavcodec/libavcodec.a", base/"libavutil/libavutil.a",
                        "-L"+str(builds/"link"), *libs, "-o", exe], check=True)
        clients[name] = exe
    return clients


def max_clips(clients, out):
    cases = []
    for ch, mode in ((8, None), (2, "mid_side")):
        n = 65536
        planes = signal(32, ch, "noise", n)
        for i, row in enumerate(planes):
            rails = [-(1 << 31), (1 << 31)-1]
            row[:2] = rails[::-1] if i % 2 else rails
        pcm = sample_bytes(planes, 32, 4)
        raw = out / f"c{ch}.raw"
        raw.write_bytes(pcm)
        env = {"VIVE_FLAC_ENCODE_ASSIGNMENT": mode} if mode else {}
        refusal = packet_api(clients["probe"],raw,ch,RATE,65535,1,"-",32,VIVE_FLAC_ENCODE_PROBE="refuse",**env)
        marker = f"Vive FLAC encode 0 ch={ch} n=65535 mode=refuse bits=32 assignment={10 if mode else 0}".encode()
        assert refusal.returncode == 23 and refusal.stderr.count(marker) == 1 and b"published 0 packets" in refusal.stderr
        for name in ("stock", "vive"):
            label = f"max-{ch}ch-{name}"
            path = out / (label+".flac")
            result = packet_api(clients[name], raw, ch, RATE, 65535, 1, path, 32, VIVE_FLAC_ENCODE_TRACE="1", **env)
            assert result.returncode == 0, result.stderr
            trace = [tuple(map(int, line.split()[1:])) for line in result.stderr.splitlines() if line.startswith(b"packet ")]
            assert [(pts, count) for pts, count, _ in trace] == [(123,65535), (65658,1)]
            data = path.read_bytes()
            pos = 42
            packets = []
            for _, _, size in trace:
                packets.append(data[pos:pos+size])
                pos += size
            assert pos == len(data)
            cases.append(Clip(label, data, packets, pcm, ch, 32, 65535))
    return cases


def oracle(clip, builds, clients, xiph, out):
    path = out / (clip.name+".flac")
    path.write_bytes(clip.stream)
    raw = clip.bits in (8, 16, 24, 32)
    options = ["--force-raw-format", "--endian=little", "--sign=signed"] if raw else []
    actual = subprocess.check_output([xiph, "--totally-silent", "-d", "-c", *options, "-"], input=clip.stream)
    if not raw:
        actual = riff_audio(actual)[2]
    if clip.bits not in (16, 32):
        width = (clip.bits + 7) // 8
        actual_values = [int.from_bytes(actual[i:i+width], "little", signed=True) for i in range(0,len(actual),width)]
        # Xiph writes 8/16/24/32-bit raw containers, left-aligned to their width.
        out_width = 2 if clip.bits <= 16 else 4
        actual = b"".join((v << (8*(out_width-width))).to_bytes(out_width,"little",signed=True) for v in actual_values)
    assert actual == clip.pcm, clip.name
    info = out / "streaminfo"
    info.write_bytes(clip.stream[8:42])
    dest = out / "stock-decoded.pcm"
    receipt = observed(decode_api(clients["decoder"], batch(out/"packets", clip.packets), info, clip.format,
                                  dest, VIVE_FLAC_STRICT="1"))
    assert receipt[1] == len(clip.packets) and dest.read_bytes() == clip.pcm
    result = json.loads(subprocess.check_output([builds/"stock/ffprobe", "-v","error","-show_packets",
                        "-show_entries","packet=pos,size", "-of","json",path]))
    sizes = [int(item["size"]) for item in result["packets"]]
    if clip.name.startswith("max-"):
        assert not sizes, (clip.name, sizes)
    cli = subprocess.run([builds/"stock/ffmpeg", "-v","error","-xerror","-f","flac","-i",path,
                          "-c:a","pcm_"+clip.format+"le","-f",clip.format+"le","pipe:1"],capture_output=True)
    if clip.name == "nested-valid-sync":
        assert sizes == [26,112] and cli.returncode and not cli.stdout
    elif sizes:
        assert cli.returncode == 0 and cli.stdout == clip.pcm, (clip.name,cli.stderr)
    return dict(name=clip.name, bits=clip.bits, channels=clip.channels, encoded_extents=list(map(len,clip.packets)),
                pcm_bytes=len(clip.pcm), stock_avcodec_frames=receipt[1], xiph_pcm=True, stock_raw_parser_sizes=sizes,
                stock_cli_exit=cli.returncode, stock_cli_pcm_bytes=len(cli.stdout))


def bindings(native, cc, out):
    view = (C.c_void_p, C.c_size_t)
    pointer = C.POINTER(WORD)
    signatures = {"flac_stream_start": [*view, *([pointer]*7)],
                  "flac_stream_block": [*view, *([pointer]*3)],
                  "flac_stream_layout": [*view, WORD, WORD, pointer],
                  "flac_stream_packet": [*view, *view, *([WORD]*4), pointer, pointer],
                  "flac_frame": [*view, *view, *([WORD]*4), pointer, pointer]}
    objects = []
    for name in signatures:
        module = "flac.vive" if name == "flac_frame" else "flac_stream.vive"
        source, obj = out/(name+".c"), out/(name+".o")
        with source.open("wb") as f:
            subprocess.run([native,"export",HERE/module,name,"vive_"+name],cwd=ROOT/"core",check=True,stdout=f)
        subprocess.run([cc,"-O2","-std=c11","-fPIC","-I",ROOT/"core/runtime","-c",source,"-o",obj],check=True)
        objects.append(obj)
    so = out/"stream.so"
    subprocess.run([cc,"-shared",*objects,"-o",so],check=True)
    lib = C.CDLL(str(so))
    for name, args in signatures.items():
        f = getattr(lib,"vive_"+name)
        f.argtypes, f.restype = args, C.c_bool
    return lib


def state():
    buf = (C.c_uint8 * 130)()
    buf[0] = buf[-1] = 0xa5
    return buf


def scan(lib, data, n, buf, clip):
    used, need = WORD(SENTINEL), WORD(SENTINEL)
    ok = lib.vive_flac_stream_packet(data, n, C.byref(buf,1), 128, clip.channels, RATE, clip.bits, clip.block,
                                     C.byref(used), C.byref(need))
    assert buf[0] == buf[-1] == 0xa5
    if not ok:
        assert used.value == need.value == SENTINEL
        return None
    return used.value, need.value


def scan_schedules(lib, clip):
    checks = []
    pcm = bytearray()
    for i, packet in enumerate(clip.packets):
        tail = clip.packets[(i+1) % len(clip.packets)]
        data = C.create_string_buffer(packet+tail)
        for mode in ("hints","irregular", *(["bytewise"] if len(packet) < 4096 else [])):
            buf = state()
            chunks = itertools.cycle((1,3,2,13,17,7,257,4093,65521))
            n, calls, longest = 0, 0, 0
            while True:
                result = scan(lib, data, n, buf, clip)
                calls += 1
                assert result is not None, (clip.name, i, mode, n)
                used, need = result
                if used:
                    assert used == n == len(packet) and need == 0, (clip.name, n, used, need)
                    break
                assert n < need <= len(packet), (clip.name, n, need, len(packet))
                longest = max(longest, need-n)
                n = need if mode == "hints" else min(len(packet), n + (1 if mode == "bytewise" else next(chunks)))
            if mode == "hints" and clip.name == "nested-valid-sync":
                assert longest >= 2*clip.block, longest
            checks.append(dict(frame=i, feed=mode, calls=calls, largest_hint=longest))
        assert scan(lib, data, len(packet)+len(tail), state(), clip) == (len(packet),0)
        width = 2 if clip.bits <= 16 else 4
        cap = clip.block * clip.channels * width
        out = (C.c_uint8 * (cap+2))()
        out[0] = out[-1] = 0xa5
        produced, consumed = WORD(SENTINEL), WORD(SENTINEL)
        assert lib.vive_flac_frame(data, len(packet), C.byref(out,1), cap, clip.channels,RATE,clip.bits,clip.block,
                                   C.byref(produced),C.byref(consumed)) and consumed.value == len(packet)
        assert out[0] == out[-1] == 0xa5
        pcm += bytes(out)[1:1+produced.value]
    assert pcm == clip.pcm
    return dict(name=clip.name, scans=checks)


def direct_errors(lib, clip):
    packet = clip.packets[0]
    bad_header = bytearray(packet[:-2])
    bad_header[6] ^= 1
    bad_type = bytearray(packet[:-2])
    bad_type[7] = 4
    for name, damaged in (("crc8", footer(bad_header)), ("crc16", packet[:-1]+bytes([packet[-1]^1])),
                          ("reserved subframe", footer(bad_type))):
        assert scan(lib, bytes(damaged), len(damaged), state(), clip) is None, name
    buf = state()
    first = scan(lib, packet, len(packet)-1, buf, clip)
    assert first == (0,len(packet))
    bad = packet[:-1] + bytes([packet[-1]^1])
    assert scan(lib, bad, len(bad), buf, clip) is None
    pkt, pad = raw_frame(8,17,[[7],[1]])
    padding = bytearray(pkt[:-2])
    padding[-1] |= 1
    damaged = bytes(footer(padding))
    stereo = Clip("padding", b"", [], b"", 2, 16, 17)
    assert pad and scan(lib,damaged,len(damaged),state(),stereo) is None
    used, needed = WORD(SENTINEL), WORD(SENTINEL)
    assert not lib.vive_flac_stream_packet(packet,len(packet),C.byref(buf,1),127,1,RATE,16,clip.block,
                                           C.byref(used),C.byref(needed))
    assert used.value == needed.value == SENTINEL and buf[0] == buf[-1] == 0xa5
    return ["header CRC", "footer CRC", "reserved subframe", "partial footer then invalid final byte",
            "nonzero padding with valid CRC", "short state"]


def direct_metadata(lib, clip):
    def checked(fn, args, expected, count):
        words = [WORD(SENTINEL) for _ in range(count)]
        ok = fn(*args, *(C.byref(w) for w in words))
        assert ok == (expected is not None)
        assert [w.value for w in words] == (expected if expected is not None else [SENTINEL]*count)
    start = lib.vive_flac_stream_start
    exact = [clip.channels,RATE,clip.bits,clip.block,len(clip.pcm)//(clip.channels*2),MASKS[clip.channels-1],1]
    checked(start, (clip.head,42), exact,7)
    for raw in (clip.head[:41],b"nope"+clip.head[4:],clip.head[:4]+b"\x81"+clip.head[5:],
                clip.head[:7]+b"\x21"+clip.head[8:]):
        checked(start,(raw,len(raw)),None,7)
    for header, expected in ((b"\xff\0\0\0",None),(b"\x80\0\0\0",None),(b"\x04\0\0",None),
                             (b"\x7e\1\2\3",[126,0x010203,0]),(b"\x84\0\0\x85",[4,133,1])):
        checked(lib.vive_flac_stream_block,(header,len(header)),expected,3)
    for value, expected in ((b"0xb",11),(b"0x3",7)):
        meta = commented(clip.head,[b"WAVEFORMATEXTENSIBLE_CHANNEL_MASK="+value])[46:]
        checked(lib.vive_flac_stream_layout,(meta,len(meta),3,7),[expected],1)
    return dict(valid_start=1, refused_starts=4, valid_block_headers=2, refused_block_headers=3, channel_masks=[11,7])


def numbered(packet, number):
    header = bytearray(packet[:6])
    header[4] = number
    return footer(bytes(header)+bytes([crc(header,8,7)])+packet[7:-2])


def command(cli, source, fmt, pcm):
    return [cli, "-f","flac","-i",source, "-c:a","pcm_"+pcm,"-f",fmt,"-"]


def host_result(cli, data, fmt, pcm, out, path_input=False):
    if path_input:
        src = out/"host-input.flac"
        src.write_bytes(data)
        return subprocess.run(command(cli,src,fmt,pcm),capture_output=True)
    return subprocess.run(command(cli,"-",fmt,pcm),input=data,capture_output=True)


def before_eof(cli, prefix, first, pcm, suffix, expected_tail, fmt="s16le", bytewise=True):
    with subprocess.Popen(command(cli,"-",fmt,fmt), stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as proc:
        try:
            data = prefix + first
            chunks = itertools.cycle((1,) if bytewise else (1,13,4093,65521))
            pos = 0
            while pos < len(data):
                chunk = data[pos:pos+next(chunks)]
                assert proc.stdin.write(chunk) == len(chunk)
                pos += len(chunk)
            assert read_before_eof(proc.stdout.fileno(),len(pcm),timeout=15) == pcm and proc.poll() is None
            if suffix:
                assert proc.stdin.write(suffix) == len(suffix)
            proc.stdin.close()
            assert proc.stdout.read() == expected_tail and proc.wait(timeout=8) == 0, proc.stderr.read()
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()


def host_checks(cli, clips, out):
    for c in clips:
        fmt = c.format+"le"
        for file in (True, False):
            result = host_result(cli,c.stream,fmt,fmt,out,file)
            assert result.returncode == 0 and result.stdout == c.pcm, (c.name,file,result.stderr)
    nested = next(c for c in clips if c.name == "nested-valid-sync")
    pkt = nested.packets[0]
    tail_pcm = struct.pack("<h", -2813) * nested.block
    tail = numbered(raw_frame(0,nested.block,[[-2813]])[0],1)
    expected = nested.pcm + tail_pcm
    for declared in (2*nested.block,0):
        data = stream([pkt,tail],nested.block,1,16,declared)
        before_eof(cli,data[:42],pkt,nested.pcm,tail,tail_pcm)
        for file in (True, False):
            wave = host_result(cli,data,"wav","s16le",out,file)
            assert wave.returncode == 0 and riff_audio(wave.stdout)[2] == expected
    before_eof(cli,nested.head,pkt,nested.pcm,b"",b"")
    max_live = []
    for c in clips:
        if c.name.startswith("max-"):
            first, last = c.packets
            boundary = c.block * c.channels * 4
            before_eof(cli,c.head,first,c.pcm[:boundary],last,c.pcm[boundary:],"s32le",bytewise=False)
            max_live.append(dict(name=c.name, first_packet_bytes=len(first), pcm_before_next_header=boundary,
                                 final_pcm_bytes=len(c.pcm)-boundary))
    three = next(c for c in clips if c.name == "assignment-2")
    # A legal application block contains uninterpreted bytes, including sync-like values.
    tag = b"VIVE"+pkt
    with_comment = commented(three.stream,[b"TITLE=stream boundary",b"WAVEFORMATEXTENSIBLE_CHANNEL_MASK=0xb"])
    decorated = with_comment[:42]+b"\x02"+len(tag).to_bytes(3,"big")+tag+with_comment[42:]
    for file in (True, False):
        wave = host_result(cli,decorated,"wav","s16le",out,file)
        assert wave.returncode == 0 and riff_audio(wave.stdout) == (16,0xb,three.pcm)
        empty = stream([],nested.block,1,16,0)
        r = host_result(cli,empty,"s16le","s16le",out,file)
        w = host_result(cli,empty,"wav","s16le",out,file)
        assert r.returncode == w.returncode == 0 and not r.stdout and riff_audio(w.stdout)[2] == b""
    good = raw_frame(8,17,[[7],[1]])[0]
    overflow = numbered(raw_frame(8,17,[[32767],[-1]])[0],1)
    bad_pad = bytearray(good[:-2])
    bad_pad[-1] |= 1
    stereo_pcm = struct.pack("<hh",7,6)*17
    corrupt = tail[:-1] + bytes([tail[-1]^1])
    head = stream([],nested.block,1,16,2*nested.block)
    errors = {
        "first bad CRC": (nested.head+pkt[:-1]+bytes([pkt[-1]^1]),b""),
        "second bad CRC": (head+pkt+corrupt,nested.pcm),
        "short second footer": (head+pkt+tail[:-1],nested.pcm),
        "partial next header": (head+pkt+tail[:3],nested.pcm),
        "reserved subframe": (nested.head+footer(pkt[:7]+b"\x04"+pkt[8:-2]),b""),
        "nonzero padding": (stream([footer(bad_pad)],17,2,16,17),b""),
        "reconstruction overflow": (stream([good,overflow],17,2,16,34),stereo_pcm),
        "declared count too small": (stream([pkt,tail],nested.block,1,16,2*nested.block-1),nested.pcm),
        "declared count too large": (stream([pkt,tail],nested.block,1,16,2*nested.block+1),expected),
        "short streaminfo": (nested.head[:-1],b""),
        "duplicate streaminfo": (nested.head[:4]+b"\0"+nested.head[5:]+nested.head[4:]+pkt,b""),
        "forbidden metadata type": (nested.head[:4]+b"\0"+nested.head[5:]+b"\xff\0\0\0"+pkt,b""),
        "short comment payload": (decorated[:42+4+len(tag)+8],b""),
    }
    for name, (broken, prior) in errors.items():
        for file in (True, False):
            raw = host_result(cli,broken,"s16le","s16le",out,file)
            wave = host_result(cli,broken,"wav","s16le",out,file)
            for result in (raw, wave):
                assert result.returncode == 1 and b"invalid or unsupported input" in result.stderr, (name,file,result.stderr)
            assert raw.stdout == prior and not wave.stdout, (name,file,len(raw.stdout),len(wave.stdout))
    named = out/"rejected.wav"
    args = command(cli,"-","wav","s16le")
    args[-1] = named
    result = subprocess.run([args[0],"-y",*args[1:]],input=head+pkt+corrupt,capture_output=True)
    assert result.returncode == 1 and b"invalid or unsupported input" in result.stderr and not named.read_bytes()
    return dict(file_and_pipe_streams=len(clips), live_first_frames=3, max_live_first_frames=max_live,
                layout_override=11, empty_streams=True,
                raw_and_wave_errors={k:len(v[1]) for k,v in errors.items()}, corrupt_named_wave_bytes=0)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--registered", type=Path, required=True, help="paired registered encoder build from flac_encode_build.py")
    p.add_argument("--xiph", type=Path, required=True)
    p.add_argument("--out", type=Path, default=ROOT/".research-cache/ffmpeg/flac-stream-oracle")
    p.add_argument("--native-c", type=Path, default=ROOT/"core/.lake/build/bin/nativeC")
    p.add_argument("--cli", type=Path)
    p.add_argument("--oracle-only", action="store_true")
    p.add_argument("--report", type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = p.parse_args()
    builds, xiph, out = (path.resolve() for path in (args.registered, args.xiph, args.out))
    out.mkdir(parents=True, exist_ok=True)
    clients = registered_clients(builds, out, args.cc)
    cases = [*clips(), *max_clips(clients, out)]
    report = dict(ffmpeg_revision=REVISION, registered_encoder="0aec8de5700471b7412107a2adb6363bea7db862",
                  xiph=subprocess.check_output([xiph,"--version"],text=True).strip(),
                  corpus=[oracle(c, builds, clients, xiph, out) for c in cases])
    if not args.oracle_only:
        lib = bindings(args.native_c.resolve(),args.cc,out)
        report["packet_scans"] = [scan_schedules(lib, c) for c in cases]
        nested = next(c for c in cases if c.name == "nested-valid-sync")
        report["scanner_refusals"] = direct_errors(lib,nested)
        report["metadata"] = direct_metadata(lib,nested)
        if args.cli:
            report["standalone"] = host_checks(args.cli.resolve(),cases,out)
    if args.report:
        args.report.write_text(json.dumps(report,indent=2)+"\n")
    print(f"{len(cases)} streams cross-decoded by stock AVCodec and Xiph")


if __name__ == "__main__":
    main()
