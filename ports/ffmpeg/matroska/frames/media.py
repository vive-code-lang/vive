# SPDX-License-Identifier: LGPL-2.1-or-later
"""Make ordinary WavPack and Matroska header-stripped FLAC tracks with the original packet payloads."""
from matroska.blocks.media import dump_bytes, element, lace_wire, nodes, packet_json, run, uint


def wavpack(stock, source, work):
    args = [stock / "ffmpeg", "-v", "error", "-y", "-i", source, "-map", "0", "-map", "0:a:0",
            "-c", "copy", "-c:a:1", "wavpack", "-frame_size:a:1", "1024", "-fflags", "+bitexact", "-flags", "+bitexact",
            "-write_crc32", "0", "-f", "matroska"]
    file, pipe = work / "wavpack-file.mkv", work / "wavpack-pipe.mkv"
    run([*args, file])
    pipe.write_bytes(run([*args, "pipe:1"]))
    return file, pipe


def strip_headers(stock, source, output, unknown=False):
    raw = source.read_bytes()
    media = packet_json(stock / "ffprobe", source)
    stream, = [s["index"] for s in media["streams"] if s["codec_name"] == "flac"]
    packets = [dump_bytes(p["data"]) for p in media["packets"] if p["stream_index"] == stream]
    prefix = b"\xff"
    assert packets and all(p.startswith(prefix) for p in packets)
    settings = uint(0x4254, 3) + element(0x4255, prefix)
    compression = element(0x6d80, element(0x6240, element(0x5034, settings)))
    track, cursor = None, 0
    def tracks(a, b):
        nonlocal track
        entries = []
        for tag, start, x, y in nodes(raw, a, b):
            if tag != 0xae:
                entries.append(raw[start:y])
                continue
            fields = {k: raw[v:z] for k, _, v, z in nodes(raw, x, y)}
            if fields[0x86] == b"A_FLAC":
                track = int.from_bytes(fields[0xd7], "big")
                entries.append(element(tag, raw[x:y] + compression))
            else:
                entries.append(raw[start:y])
        return b"".join(entries)
    def block(wire):
        nonlocal cursor
        width = 9-wire[0].bit_length()
        number = int.from_bytes(wire[:width], "big") - (1 << (7*width))
        if number != track:
            return wire
        start = width + 3
        mode = (wire[start-1] >> 1) & 3
        count = wire[start] + 1 if mode else 1
        full = packets[cursor:cursor+count]
        assert len(full) == count
        assert wire[start:] == (lace_wire(full, mode) if mode else full[0])
        cursor += count
        stripped = [p[len(prefix):] for p in full]
        return wire[:start] + (lace_wire(stripped, mode) if mode else stripped[0])
    def cluster(a, b):
        items = []
        for tag, start, x, y in nodes(raw, a, b):
            if tag == 0xa3:
                items.append(element(tag, block(raw[x:y])))
            elif tag == 0xa0:
                group = [element(k, block(raw[v:z])) if k == 0xa1 else raw[u:z]
                         for k, u, v, z in nodes(raw, x, y)]
                items.append(element(tag, b"".join(group)))
            else:
                items.append(raw[start:y])
        return b"".join(items)
    (_, _, _, header_end), (segment, _, a, b) = nodes(raw, 0, len(raw))
    body = []
    for tag, start, x, y in nodes(raw, a, b):
        if tag == 0x1654ae6b:
            body.append(element(tag, tracks(x, y)))
        elif tag == 0x1f43b675:
            body.append(element(tag, cluster(x, y)))
        elif tag in (0x1549a966, 0x1254c367):
            body.append(raw[start:y])
    assert track is not None and cursor == len(packets)
    output.write_bytes(raw[:header_end] + element(segment, b"".join(body), unknown=unknown))
    return output
