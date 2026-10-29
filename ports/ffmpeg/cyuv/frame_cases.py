"""Exercise the registered decoders with AVBufferRef-backed packets and frame planes."""
import errno
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys

from pixels import FILMS, pixels
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from upstream.avclient import client_link

INVALID = -1094995529  # AVERROR_INVALIDDATA
MODES = ("shared", "separate", "negative", "prefix", "input-gap", "input-active",
         "input-padding", "short-view", "readonly", "plane-overlap", "enomem")
REFUSED_SPANS = {"input-active", "input-padding", "short-view", "readonly", "plane-overlap", "overdeclared"}


def fixtures(output):
    # Unequal Y/U/V tables exercise all three predictors and the row reset.
    table = bytes(((-90, 43, -15)[i // 16] + 9 * (i & 15)) & 255 for i in range(48))
    planar = table + bytes.fromhex("6cb1f2 d324e7 8e53fd 1c7b09")
    raw = bytes((13 * i + 27) & 255 for i in range(32))
    packets = {"planar": planar, "raw": raw, "short": planar[:-1], "empty": b""}
    for name, data in packets.items():
        (output / (name + ".pkt")).write_bytes(data)
    return packets


def guard_receipt(stderr):
    line = next(line for line in stderr.decode().splitlines() if line.startswith("receipt "))
    fields = {name: int(value) for name, value in re.findall(r"(\w+)=(-?\d+)", line)}
    assert fields["attached"] == fields["released"], fields
    return fields


def call(client, codec, width, height, file, mode, api, dest):
    args = [client, codec, str(width), str(height), file, mode, api]
    result = subprocess.run(args, capture_output=True, timeout=30,
                            preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CORE, (0, 0)))
    dest.with_suffix(".stderr").write_bytes(result.stderr)
    dest.with_suffix(".raw").write_bytes(result.stdout)
    return result


def exercise(client, codec, selected, packets, directory):
    direct = ("shared", "input-active", "readonly", "negative", "overdeclared")
    jobs = [(kind, mode, "public", 8, 2) for kind in ("raw", "planar") for mode in MODES
            if kind == "planar" or mode != "plane-overlap"]
    jobs += [(kind, mode, "direct", 8, 2) for kind in ("raw", "planar") for mode in direct]
    jobs += [("short", "shared", "public", 8, 2), ("empty", "shared", "direct", 8, 2),
             ("planar", "shared", "direct", 6, 2), ("planar", "shared", "direct", 8, 3)]
    rows = []
    for kind, mode, api, width, height in jobs:
        name = f"{codec}-{kind}-{mode}-{api}-{width}x{height}"
        result = call(client, codec, width, height, directory / (kind + ".pkt"),
                      mode, api, directory / name)
        row = {"case": name, "status": result.returncode, "pixel_bytes": len(result.stdout)}
        rows.append(row)
        if mode == "overdeclared" and not selected:
            assert result.returncode in (-signal.SIGSEGV, -signal.SIGBUS), name
            continue
        assert result.returncode == 0, name
        seen = guard_receipt(result.stderr)
        row["frame"] = seen
        if (width, height) != (8, 2) or kind in ("empty", "short") or mode == "enomem" or (selected and mode in REFUSED_SPANS):
            assert not seen["got"] and seen["ret"] == (-errno.ENOMEM if mode == "enomem" else INVALID)
            assert not result.stdout
            if selected:
                assert not any(seen[key] for key in ("changed", "packet", "padding"))
            continue

        assert seen["got"] == 1 and seen["live"] > 0
        assert seen["ret"] == (len(packets[kind]) if api == "direct" else 0)
        if mode == "negative" and kind == "planar" and not selected:
            assert result.stdout == bytes([0xa5]) * 24 and not seen["changed"]
        elif mode not in ("input-active", "plane-overlap"):
            assert result.stdout == pixels(codec, width, height, packets[kind])
        if mode == "prefix":
            assert seen["live"] == 2
        if mode == "separate":
            assert seen["live"] == (3 if kind == "planar" else 1)
        if mode == "input-gap":
            assert not seen["packet"] and not seen["padding"]
        if mode == "input-active":
            assert seen["packet"] == 1
        if mode == "input-padding":
            assert not seen["packet"] and seen["padding"] == 1
        if mode == "readonly":
            assert seen["changed"] == 1
    return rows


def build_client(build, source, client):
    link = client_link(build)
    link[1:1] = ["-I", build, "-I", build / "src", Path(__file__).with_name(source)]
    link[link.index("-o") + 1] = client
    subprocess.run(link, cwd=build, check=True)


def run(build, arm, films, output, client=None):
    output.mkdir()
    if client is None:
        client = output / "frames"
        build_client(build, "frame_client.c", client)
    packets = fixtures(output)
    rows = []
    for codec, (_, width, height, _) in FILMS.items():
        rows.extend(exercise(client, codec, arm == "vive", packets, output))
        for edge in ("first", "last"):
            file = films / f"{codec}-{edge}.packet"
            packet = file.read_bytes()
            for api in ("public", "direct"):
                name = f"{codec}-film-{edge}-{api}"
                result = call(client, codec, width, height, file, "default", api, output / name)
                assert result.returncode == 0, name
                seen = guard_receipt(result.stderr)
                if codec == "aura" and edge == "last":
                    assert len(packet) == 13984 and seen["ret"] == INVALID
                    assert not seen["got"] and not seen["calls"] and not result.stdout
                else:
                    assert seen["got"] == 1 and seen["live"] > 0
                    assert seen["ret"] == (len(packet) if api == "direct" else 0)
                    assert result.stdout == pixels(codec, width, height, packet)
                rows.append({"case": name, "status": result.returncode, "frame": seen,
                             "pixel_bytes": len(result.stdout)})
    return rows
