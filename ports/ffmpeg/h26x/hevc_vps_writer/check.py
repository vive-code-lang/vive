"""Compare the public HEVC VPS writer and QSV's VPS construction with stock FFmpeg."""
import argparse
from pathlib import Path
import re
import signal
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
START = b"\x00\x00\x00\x01"
HEADER = struct.Struct("=15I")


def direct_cases():
    def record(pid, seed, layers, max_layers, pflags, lflags, flags, sets=1, hrd=0):
        limits = (0, 1, 0x80000000, 0xffffffff, 60000, 1001)
        return (0, 0xa5, seed, pid, max_layers, layers, pflags, lflags, flags,
                limits[seed % len(limits)], limits[(seed + 3) % len(limits)],
                sets, hrd, seed & 15, 0)

    for pid in range(32):
        for layers in range(1, 8):
            for timing in (0, 2, 6):
                seed = ((pid * 7 + layers) * 0x79b135e9 + timing) & 0xffffffff
                max_layers = (1, layers, 64)[(pid + timing) % 3]
                yield record(pid, seed, layers, max_layers, seed & 63, (seed >> 11) & 63,
                             timing | (seed & 1))
    for profile_mask in range(64):
        for level_mask in (0, 63, profile_mask, profile_mask ^ 63):
            yield record(0, 0xb74296c1 ^ profile_mask, 7, 2, profile_mask, level_mask, 7)
    # Two initial byte values reveal which reservoir bytes reached memory
    # before an unsupported feature returns without flushing its final bits.
    for layers in range(1, 8):
        for max_layers in (1, layers + 1):
            for sets, hrd in ((2, 0), (1024, 0), (1, 1), (1, 31), (2, 1), (1, 0)):
                seed = 0x73db18fa + layers + hrd
                row = record(layers, seed, layers, max_layers, 63, 37, 7, sets, hrd)
                for canary in (0x55, 0xaa):
                    yield (row[0], canary, *row[2:])
    yield record(7, 0x12345678, 3, 3, 3, 2, 1, hrd=3)


def make_client(build):
    name = "hevc-vps-writer-client"
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", name], cwd=build, check=True)
    return build / name


def call(exe, rows):
    payload = bytearray()
    for header, data in rows:
        payload += HEADER.pack(*header)
        payload += data
    run = subprocess.run([exe], input=payload, capture_output=True, check=True)
    results, at = [], 0
    for header, _ in rows:
        ret, unchanged, size = struct.unpack_from("=iiI", run.stdout, at)
        at += 12
        assert len(run.stdout) >= at + size, header
        results.append((ret, unchanged, run.stdout[at:at + size]))
        at += size
    assert at == len(run.stdout)
    return results, run.stderr


def compare(clients, rows):
    original, expected_logs = call(clients[0], rows)
    candidate, actual_logs = call(clients[1], rows)
    if actual_logs != expected_logs:
        a, b = expected_logs.splitlines(), actual_logs.splitlines()
        index = next(i for i in range(max(len(a), len(b))) if a[i:i + 1] != b[i:i + 1])
        raise AssertionError(("diagnostic", a[index:index + 1], b[index:index + 1]))
    for i, (expected, actual) in enumerate(zip(original, candidate)):
        if expected != actual:
            at = next((j for j, (a, b) in enumerate(zip(expected[2], actual[2])) if a != b), None)
            raise AssertionError(("writer case", i, rows[i][0], expected[:2], actual[:2], "byte", at))
    return original


def direct(clients):
    rows = list(direct_cases())
    original = compare(clients, [(row, b"") for row in rows])
    tight = []
    rejected = 0
    for row, (ret, unchanged, data) in zip(rows, original):
        canary = bytes([row[1]])
        start = 8 + (row[2] & 7)
        assert unchanged and data[:start] == canary * start and data[-8:] == canary * 8
        if row[11] > 1 or ((row[8] & 2) and row[12]):
            assert ret < 0 and data[start:-8] != canary * (len(data) - start - 8), row
            rejected += 1
        else:
            assert ret > 0 and data[start + ret:] == canary * (len(data) - start - ret), row
            for capacity in (ret, ret + 1):
                tight.append(((*row[:-1], capacity), b""))
    compare(clients, tight)
    print(f"{len(rows)} direct VPS inputs, {rejected} partial-write refusals, "
          f"{len(tight)} successful exact and one-byte-spare buffers")
    short_buffers(clients, rows, original)


def short_buffers(clients, rows, original):
    words = [int(subprocess.check_output([exe, "reservoir"])) for exe in clients]
    assert words[0] == words[1]
    word = words[0]
    row, full = next((r, result[0]) for r, result in zip(rows, original)
                     if result[0] > 3 * word and result[0] % word)
    passing = [((*row[:-1], full - dropped * word), b"") for dropped in (1, 2)]
    refused = next(r for r, result in zip(rows, original) if result[0] < 0)
    passing.extend([((*refused[:-1], capacity), b"") for capacity in (word - 1, word, word + 1)])
    observed = compare(clients, passing)
    assert [x[0] for x in observed[:2]] == [full - word, full - 2 * word]
    assert all(x[0] < 0 for x in observed[2:])
    # A lost reservoir can leave enough space for the last few bytes. Taking
    # one further byte away makes the pinned writer assert during its flush.
    fatal = HEADER.pack(*row[:-1], full - word - 1)
    with tempfile.TemporaryDirectory() as work:
        outcomes = [subprocess.run([exe], input=fatal, capture_output=True, cwd=work) for exe in clients]
    assert all(run.returncode == -signal.SIGABRT and b"Assertion" in run.stderr for run in outcomes)
    assert [s for s in outcomes[0].stderr.splitlines() if b"Assertion" not in s] == [
        s for s in outcomes[1].stderr.splitlines() if b"Assertion" not in s]
    print(f"{word * 8}-bit reservoir: five below-capacity byte/log comparisons and "
          "one isolated flush assertion matched")


def nals(stream):
    return [unit for unit in re.split(b"\x00\x00+\x01", stream.read_bytes())[1:] if len(unit) >= 2]


def qsv_parameters(stream, include_pps):
    units = nals(stream)
    sps = (u for u in units if (u[0] >> 1) & 63 == 33)
    pps = next((START + u for u in units if (u[0] >> 1) & 63 == 34), b"") if include_pps else b""
    for data in dict.fromkeys(sps):
        yield START + data + pps


def qsv_record(data, alloc_limit=0):
    return ((1, alloc_limit, *(0,) * 12, len(data)), data)


def qsv(clients, paths):
    malformed = [b"", START + b"\x26\x01\x80", START + b"\x42\x01", START + b"\x42\x01\xff\xff"]
    records = [qsv_record(data) for data in malformed]
    real = list(dict.fromkeys(data for path in paths for pps in (False, True)
                              for data in qsv_parameters(path, pps)))
    records.extend(qsv_record(data) for data in real)
    if real:
        records.append(qsv_record(real[0], 1))
    products = {}
    for (_, data), (ret, same, out) in zip(records, compare(clients, records)):
        assert out[-64:] == bytes(64)
        payload = out[:-64]  # AV_INPUT_BUFFER_PADDING_SIZE in the pinned ABI.
        if ret < 0:
            assert same and payload == data
        else:
            assert not same and payload.startswith(START + b"\x40\x01") and payload.endswith(data)
            products[data] = payload[:-len(data)]
    print(f"{len(records)} calls through pinned QSV generate_fake_vps, "
          f"{len(products)} distinct accepted extradata buffers")
    return products


def frames(binary, data):
    cmd = [binary, "-nostdin", "-v", "error", "-threads", "1", "-f", "hevc", "-i", "pipe:0",
           "-map", "0:v:0", "-f", "framecrc", "-"]
    return subprocess.run(cmd, input=data, capture_output=True, check=True).stdout


def qualify(stock, checked, streams, samples):
    clients = [make_client(p) for p in (stock, checked)]
    direct(clients)
    data = list(streams)
    if samples:
        data += sorted(p for p in (samples / "hevc-conformance").iterdir() if p.suffix in (".bit", ".bin"))
    products = qsv(clients, data)
    for path in streams:
        source = next(qsv_parameters(path, True))
        units = nals(path)
        rewritten = products[source] + b"".join(START + u for u in units if (u[0] >> 1) & 63 != 32)
        original = frames(stock / "ffmpeg", path.read_bytes())
        a, b = (frames(p / "ffmpeg", rewritten) for p in (stock, checked))
        count = sum(line.startswith(b"0,") for line in original.splitlines())
        assert count and original == a == b, path
        print(f"{path.name}: {count} decoded frames matched with QSV-produced VPS")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("checked", type=Path)
    cli.add_argument("streams", type=Path, nargs="*")
    cli.add_argument("--fate-samples", type=Path)
    args = cli.parse_args()
    qualify(args.stock.resolve(), args.checked.resolve(), args.streams, args.fate_samples)
