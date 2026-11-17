"""Compare the registered TrueHD core BSF with FFmpeg 8.1.1's public packet API."""
import argparse
import errno
import hashlib
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link

INVALID = -int.from_bytes(b"INDA", "little")
EOF = -int.from_bytes(b"EOF ", "little")
AGAIN = -errno.EAGAIN
SYNC = bytes.fromhex("f8726fba")


def client(build, exe):
    if (build / "ffprobe").is_file():
        args = client_link(build)
        args[args.index("ffprobe_g")] = str(exe)
        subprocess.run([args[0], "-I.", "-Isrc", HERE / "client.c", *args[1:]], cwd=build, check=True)
    else:
        rule = ("include ffbuild/config.mak\nclient:\n"
                "\t$(CC) $(LDFLAGS) -I. -Isrc \"$(CLIENT)\" -o \"$(EXE)\" "
                "libavcodec/libavcodec.a libavutil/libavutil.a "
                "$(EXTRALIBS-avcodec) $(EXTRALIBS-avutil) $(EXTRALIBS)\n")
        subprocess.run(["make", "-sf", "-", "client", f"CLIENT={HERE / 'client.c'}", f"EXE={exe}"],
                       cwd=build, input=rule, text=True, check=True)


def access_units(raw):
    at = 0
    while at < len(raw):
        length = (int.from_bytes(raw[at:at+2], "big") & 0xfff) * 2
        assert 4 <= length <= len(raw)-at
        yield raw[at:at+length]
        at += length


def checksum(header):
    """The MLP big-endian 0x002d CRC is XORed with the preceding 16 bits."""
    crc = 0
    for byte in header[:-4]:
        crc ^= byte << 8
        for _ in range(8):
            crc = ((crc << 1) ^ (0x2d if crc & 0x8000 else 0)) & 0xffff
    return bytes((crc >> 8 ^ header[-4], (crc & 0xff) ^ header[-3]))


def major(template, count, extension):
    header = bytearray(template[:26])
    header[16] = (header[16] & 15) | (count << 4)
    header[25] &= 0xfe
    if extension is not None:
        header[25] |= 1
        header.extend((extension << 4, 0x3c))
        header.extend(bytes(range(extension * 2)))
    header.extend((0, 0))
    header[-2:] = checksum(header)
    return header


def frame(header, count, optional, trim):
    table = bytearray()
    payload = bytearray()
    for i in range(count):
        payload.extend(bytes([0x51+i]) * (i+1)*2)
        fields = ((int(bool(optional & (1 << i))) << 3) | (i+1)) << 12
        table.extend((fields | len(payload)//2).to_bytes(2, "big"))
        if optional & (1 << i):
            table.extend((0xe135+i).to_bytes(2, "big"))
    body = header + table + payload + (b"extra!" if trim else b"")
    return (2+len(body)//2).to_bytes(2,"big") + bytes.fromhex("9b72") + body


def scenarios(frames):
    commands, expected = [], []
    packet_id = 0

    def send(data, rc=0, *, shared=False, limit=0, hold=False):
        nonlocal packet_id
        packet_id += 1
        commands.append(f"S {packet_id} {int(shared)} {limit} {int(hold)} {data.hex()}")
        expected.append(rc)
        return packet_id

    def receive(rc):
        commands.append("R")
        expected.append(rc)

    first, second = frames[:2]
    assert first[4:8] == SYNC and not second.startswith(SYNC, 4)
    n = 28 + (2 + 2*(first[30] >> 4) if first[29] & 1 else 0)
    template = first[4:4+n]
    assert checksum(template) == template[-2:]
    commands.extend(("P", "O"))
    receive(AGAIN)
    for i, packet in enumerate(frames):
        send(packet, shared=bool(i & 1))
    commands.append("D")
    receive(EOF)
    commands.append("F")
    receive(AGAIN)
    after_flush = send(second, shared=True)
    after_major = send(first, shared=True)
    after_minor = send(second, shared=True)
    for data in (b"", b"abc", b"\0\1\xff\xaa", b"\0\x40\xff\xaa"):
        send(data, INVALID)
    send(bytes.fromhex("00048000") + SYNC, -1)
    bad_crc = bytearray(first)
    bad_crc[4+n-1] ^= 0x80
    send(bad_crc, INVALID)
    retained = send(second, shared=True)
    send(frame(major(template, 5, None), 5, 3, True), INVALID)
    send(second, INVALID)
    commands.append("F")
    reset = send(second)
    # Major and minor frames exercise all sixteen optional-word masks and the
    # direct, extended and maximum-length major headers.
    for count in range(5):
        for mask in range(1 << count):
            header = major(template, count, (None,0,1,15)[mask % 4])
            send(frame(header, count, mask, True), shared=bool(mask & 1))
            send(frame(b"", count, mask, False), shared=True)
    # Bit reading uses the supplied packet size independently of declared length.
    send(first)
    for size in (4,6,8,10,12):
        send((size//2).to_bytes(2,"big") + b"\x44\x12" + bytes(size-4), shared=True)
    send(b"\x00\x02" + first[2:], shared=True)
    commands.append("F")
    failed = send(first, -errno.ENOMEM, shared=True, limit=1)
    receive(AGAIN)  # the failed rewrite consumed the packet
    after_nomem = send(second, shared=True)
    retried = send(first, shared=True)
    unique = send(first, limit=1, hold=True)  # unique storage needs no allocation
    commands += ["D"]
    receive(EOF)
    commands += ["F","C","U"]
    key = dict(after_flush=after_flush, after_major=after_major, after_minor=after_minor,
               retained=retained, reset=reset, failed=failed, after_nomem=after_nomem,
               retried=retried, unique=unique)
    return "\n".join(commands)+"\n", expected, key


def cold_crc(frames):
    first, second = frames[:2]
    size = 28 + (2 + 2*(first[30] >> 4) if first[29] & 1 else 0)
    header_end = 4 + size
    cold_only = bytearray(first)
    cold_only[header_end-2:header_end] = cold_only[header_end-4:header_end-2]
    script = ["O", f"S 1 1 0 0 {first.hex()}", f"S 2 0 0 0 {second.hex()}",
              f"S 3 1 0 0 {cold_only.hex()}", "P", f"S 4 0 0 0 {cold_only.hex()}",
              f"S 5 1 0 0 {first.hex()}", f"S 6 1 0 0 {second.hex()}", "D","R","C"]
    return "\n".join(script)+"\n", [INVALID,0,0,INVALID,0,0,EOF]


def run(exe, script, log):
    proc = subprocess.run([exe], input=script, text=True, capture_output=True)
    log.write_text(proc.stdout)
    proc.check_returncode()
    assert not proc.stderr, proc.stderr
    return proc.stdout


def inspect(trace, expected, keys, count):
    rows = [line.split() for line in trace.splitlines()]
    results = [int(row[1]) for row in rows if row[0] == "receive"]
    assert results == expected, [(i,a,b) for i,(a,b) in enumerate(zip(results,expected)) if a != b]
    packets = {int(row[1]):row for row in rows if row[0] == "packet"}
    data = lambda i: bytes.fromhex(packets[i][-1])
    actual = b"".join(data(i) for i in range(1,count+1))
    assert hashlib.md5(actual).hexdigest() == "3aa5d0c7825051f3657b71fd6135183b"
    assert len(data(keys["after_flush"])) == len(data(keys["reset"])) == 4
    assert data(keys["after_minor"]) == data(keys["retained"]) == data(keys["after_nomem"]) == data(2)
    assert data(keys["after_major"]) == data(keys["retried"]) == data(keys["unique"]) == data(1)
    assert keys["failed"] not in packets
    assert packets[keys["unique"]][3] == "1" and packets[keys["retried"]][3] == "0"
    return len(actual), len(results), len(packets)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock-build", "vive-build", "sample", "out"):
        parser.add_argument("--" + arg, required=True, type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    frames = list(access_units(args.sample.read_bytes()))
    script, expected, keys = scenarios(frames)
    cold_script, cold_status = cold_crc(frames)
    traces = []
    for mode, build in (("stock", args.stock_build.resolve()), ("vive", args.vive_build.resolve())):
        exe = out / ("client-" + mode)
        client(build, exe)
        symbols = subprocess.check_output(["nm", "-u", build / "libavcodec/bsf/truehd_core.o"], text=True)
        imports = {line.split()[-1].lstrip("_") for line in symbols.splitlines() if line.split()}
        roots = {name for name in imports if name.startswith("vive_")}
        assert roots == ({"vive_bsf_truehd_filter", "vive_bsf_truehd_copy"} if mode == "vive" else set())
        trace = run(exe, script, out / (mode + ".trace"))
        byte_count, receives, packets = inspect(trace, expected, keys, len(frames))
        cold = run(exe, cold_script, out / (mode + "-cold.trace"))
        assert [int(r.split()[1]) for r in cold.splitlines() if r.startswith("receive ")] == cold_status
        traces.append(trace + cold)
    assert traces[0] == traces[1], next(((a, b) for a, b in zip(*(t.splitlines() for t in traces)) if a != b),
                                        "trace lengths differ")
    print(f"{len(frames)} Atmos access units, {byte_count} filtered bytes, {receives} receive statuses, "
          f"{packets} output packets matched including references, metadata, diagnostics and allocation recovery. "
          f"{len(cold_status)} fresh-process CRC statuses matched.")


if __name__ == "__main__":
    main()
