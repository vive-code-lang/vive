"""Replay AV1 and EVC packet schedules through two public FFmpeg BSF builds."""
import argparse
from pathlib import Path
import shlex
import struct
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FIXTURE = ROOT / "benchmarks/studies/ffmpeg/reservation_products/formats/av1/r210-source.ivf"


def av1_packets(path=FIXTURE):
    data = path.read_bytes()
    at = 32
    while at < len(data):
        size, _ = struct.unpack_from("<IQ", data, at)
        yield data[at + 12:at + 12 + size]
        at += 12 + size


def obu(kind, payload):
    size = len(payload)
    header = bytearray([kind << 3 | 2])
    while size >= 128:
        header.append(0x80 | (size & 127))
        size >>= 7
    return bytes(header) + bytes([size]) + payload


def nal(kind, payload):
    body = bytes([(kind + 1) << 1, 0]) + payload
    return len(body).to_bytes(4, "big") + body


def ue(value):
    bits = format(value + 1, "b")
    return "0" * (len(bits) - 1) + bits


def rbsp(bits):
    bits += "1"
    bits += "0" * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, "big")


def sps(profile):
    # Monochrome 32x32, eight-bit samples, one temporal layer. The main
    # profile uses four explicit POC bits to exercise equal and changing POCs.
    bits = ue(0) + f"{profile:08b}{20:08b}" + "0" * 64
    bits += ue(0) + ue(32) * 2 + ue(0) * 2
    bits += "0" * 10 + str(profile) + "00"
    if profile:
        bits += ue(0)
    return nal(24, rbsp(bits + ue(0) * 3 + "00"))


def schedule():
    rows = []
    def open_filter(name, extra=b""):
        rows.append(f"open {name} {extra.hex() or '-'}")
    def send(payload, timed=True):
        rows.append(f"send {int(timed)} {payload.hex() or '-'}")
    def receive(status, payload=b"", keep=False, limit=0):
        rows.append(f"receive {status} {payload.hex() or '-'} {int(keep)} {limit}")

    first, second, third = av1_packets()
    delimiter = first[:2]
    seq = first[2:15]
    assert delimiter == b"\x12\0" and seq[:2] == b"\x0a\x0b"
    one, two, three = first[15:], second[2:], third[2:]
    pad = b"\x7a\x01\x80"
    existing = b"\x1a\x01\x88"
    open_filter("av1_frame_merge")
    receive("again")
    send(delimiter + seq, False)
    receive("again")
    send(one)
    receive("again")
    send(delimiter)
    receive("ok", first, keep=True)
    send(two)
    receive("again")
    rows.append("eof")
    receive("ok", second)
    receive("eof")
    rows.extend(("flush", "release"))
    send(seq)
    receive("bad")
    send(delimiter + delimiter)
    receive("bad")
    send(delimiter)
    receive("again")
    rows.append("flush")
    send(one)
    receive("bad")
    send(b"\xff")
    receive("bad")
    send(b"")
    receive("bad")
    rows.append("close")

    open_filter("av1_frame_split")
    receive("again")
    send(first)
    receive("ok", first)
    send(first + two + three + pad)
    receive("ok", first)
    receive("ok", two)
    receive("ok", three + pad, keep=True)
    receive("again")
    rows.extend(("flush", "close", "release"))
    open_filter("av1_frame_split", seq)
    send(first + existing + existing)
    receive("ok", first)
    receive("ok", existing)
    receive("ok", existing)
    # Stock CBS re-encoded the second R210 frame with show_frame=0 and
    # showable_frame=1. Its 91 tile bytes are unchanged.
    hidden_header = bytes.fromhex("2900f020000011a3b8038e60824b02028000")
    hidden = obu(6, hidden_header + two[19:])
    send(first + hidden + three)
    receive("ok", first)
    receive("ok", hidden)
    receive("ok", three)
    send(first + two)
    receive("ok", first)
    receive("oom", limit=1)
    send(first + two)
    receive("ok", first)
    rows.append("flush")
    receive("again")
    # The first R210 frame has 106 header bits and a single tile. Replace
    # its alignment with trailing_bits() to form a standalone header OBU.
    header = obu(3, one[3:16] + bytes([(one[16] & 0xc0) | 0x20]))
    tile = obu(4, one[17:])
    separated = delimiter + seq + header + tile
    send(separated + two + pad)
    receive("ok", separated)
    receive("ok", two + pad)
    # A tile group after a completed frame forces passthrough of the suffix.
    send(first + tile + two)
    receive("ok", first)
    receive("ok", tile + two)
    send(b"\xff")
    receive("ok", b"\xff")
    tiled = first + b"\x42\x01\x00" + two
    send(tiled)
    receive("ok", tiled)
    rows.append("eof")
    receive("eof")
    rows.append("close")

    pps = nal(25, rbsp(ue(0) * 5 + "01" + ue(0) + "00000"))
    idr = nal(1, rbsp(ue(0) + ue(2) + "0"))
    filler = nal(27, b"\xab\xcd")
    sei = nal(28, b"\x80")
    for profile in (0, 1):
        open_filter("evc_frame_merge")
        receive("again")
        setup = sps(profile) + pps
        send(setup)
        receive("again")
        send(sei + idr + filler)
        receive("ok", setup + sei + idr, keep=True)
        slice0 = nal(0, rbsp(ue(0) + ue(1) + ("0000" if profile else "")))
        slice1 = nal(0, rbsp(ue(0) + ue(1) + ("0001" if profile else "")))
        send(slice0)
        if profile:
            receive("again")
            send(slice1)
            receive("ok", slice0 + slice1)
        else:
            receive("ok", slice0)
        send(filler, False)
        receive("again")
        rows.append("eof")
        receive("ok", filler)
        receive("eof")
        rows.extend(("flush", "release"))
        send(idr)
        receive("bad")
        rows.append("close")
    open_filter("evc_frame_merge")
    for malformed in (b"\0" * 4, b"\x80\0\0\0", b"\0\0\0\x04\x02",
                      b"\0\0\0\x02\x80\0", b"\0\0\0\x02\0\0"):
        send(malformed)
        receive("bad")
    for kind in (24, 25):
        send(nal(kind, rbsp(ue(300))))
        receive("bad")
    for length in (1, 2, 3):
        send(bytes(length))
        receive("bad")
        receive("bad")
        rows.append("flush")
    send(filler)
    receive("oom", limit=1)
    send(filler)
    receive("again")
    rows.append("eof")
    receive("oom", limit=1)
    receive("eof")
    rows.append("close")
    return "\n".join(rows) + "\n"


def whole_frames(packet):
    # These FATE files use complete frame OBUs and show-existing headers.
    # Each occurs at the end of a frame packet.
    cuts = []
    pos = 0
    while pos < len(packet):
        header = packet[pos]
        pos += 1 + bool(header & 4)
        size = shift = 0
        while True:
            octet = packet[pos]
            pos += 1
            size |= (octet & 127) << shift
            if octet < 128:
                break
            shift += 7
        pos += size
        if (header >> 3) & 15 in (3, 6):
            cuts.append(pos)
    stops = [0, *cuts[:-1], len(packet)]
    return [packet[a:b] for a, b in zip(stops, stops[1:])]


def fate_schedule(samples):
    rows = []
    films = ("decode_model", "film_grain", "frames_refs_short_signaling",
             "non_uniform_tiling", "seq_hdr_op_param_info", "switch_frame")
    for name in films:
        packets = list(av1_packets(samples / "av1" / (name + ".ivf")))
        rows.append("open av1_frame_split -")
        for packet in packets:
            rows.append("send 1 " + packet.hex())
            rows.extend("receive ok " + frame.hex() + " 0 0" for frame in whole_frames(packet))
        rows.extend(("eof", "receive eof - 0 0", "close", "open av1_frame_merge -"))
        pending = None
        for packet in packets:
            for i, frame in enumerate(whole_frames(packet)):
                rows.append("send 1 " + frame.hex())
                if i == 0 and pending is not None:
                    rows.append("receive ok " + pending.hex() + " 0 0")
                else:
                    rows.append("receive again - 0 0")
            pending = packet
        rows.extend(("eof", "receive ok " + pending.hex() + " 0 0", "receive eof - 0 0", "close"))

    data = (samples / "evc/akiyo_cif.evc").read_bytes()
    pos = 0
    au = bytearray()
    rows.append("open evc_frame_merge -")
    while pos < len(data):
        size = int.from_bytes(data[pos:pos + 4], "big")
        chunk = data[pos:pos + 4 + size]
        kind = (chunk[4] >> 1) - 1
        rows.append("send 1 " + chunk.hex())
        au.extend(chunk)
        if kind in (0, 1):
            # Akiyo uses the EVC baseline profile, one coded NAL per picture.
            rows.append("receive ok " + au.hex() + " 0 0")
            au.clear()
        else:
            rows.append("receive again - 0 0")
        pos += len(chunk)
    rows.extend(("eof", "receive eof - 0 0", "close"))
    return "\n".join(rows) + "\n"


def timestamp_replacement():
    start, end = nal(27, b"\x80"), nal(28, b"\x80")
    return "\n".join(("open evc_frame_merge -", "send 0 " + start.hex(), "receive again - 0 0",
                      "send 1 " + end.hex(), "receive again - 0 0", "eof",
                      "receive ok " + (start + end).hex() + " 0 0", "close", ""))


def probe(role, build, link, out, cc):
    config = dict(x.split("=", 1) for x in (build / "ffbuild/config.mak").read_text().splitlines()
                  if x.startswith("EXTRALIBS-"))
    exe = out / ("probe-" + role)
    flags = shlex.split(config["EXTRALIBS-avcodec"] + " " + config["EXTRALIBS-avutil"])
    include = build / "src"
    command = [cc, "-std=c11", "-I", include, "-I", build, HERE / "client.c", "-o", exe,
               build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a"]
    if link:
        command += ["-L", link]
    subprocess.run([*command, *flags], check=True)
    return exe


def run(exe, trace, cases):
    with trace.open("w") as f:
        subprocess.run([exe], input=cases, text=True, stdout=f, check=True)
    return trace.read_bytes()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--checked", type=Path, required=True)
    p.add_argument("--link", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--cc", default="cc")
    p.add_argument("--fate-samples", type=Path, help="replay six AV1 IVF films and EVC Akiyo")
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    cases = schedule()
    binaries = [probe("stock", args.stock, None, args.out, args.cc),
                probe("checked", args.checked, args.link, args.out, args.cc)]
    stock, checked = [run(exe, args.out / (exe.name + ".trace"), cases) for exe in binaries]
    if stock != checked:
        raise SystemExit("Stock and checked packet/lifetime traces differ: " + str(args.out))
    print(stock.decode().splitlines()[-1])
    stock, checked = [run(exe, args.out / (exe.name + "-replacement.trace"), timestamp_replacement())
                      for exe in binaries]
    prefix = b"2 inputs, 1 outputs, 3 receives, "
    stock_packets, stock_owners = stock.split(prefix)
    checked_packets, checked_owners = checked.split(prefix)
    if stock_packets != checked_packets or checked_owners.strip() != b"2 released":
        raise SystemExit("EVC timestamp replacement changed packet output or retained an input")
    print("EVC timestamp replacement: stock", stock_owners.decode().splitlines()[0],
          "and checked", checked_owners.decode().strip())
    if args.fate_samples:
        corpus = fate_schedule(args.fate_samples)
        stock, checked = [run(exe, args.out / (exe.name + "-fate.trace"), corpus) for exe in binaries]
        if stock != checked:
            raise SystemExit("FATE stock and checked traces differ")
        print("FATE", stock.decode().splitlines()[-1])


if __name__ == "__main__":
    main()
