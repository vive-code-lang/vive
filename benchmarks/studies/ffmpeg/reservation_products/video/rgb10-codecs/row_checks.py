"""Check the numeric replacements through the checked row ABI, including fallback layouts."""
import ctypes as c
import subprocess

P, N, U = c.POINTER(c.c_uint8), c.c_size_t, c.c_uint64


def span(data):
    data = bytearray(b"\xA5" + data + b"\x5A")
    view = (c.c_uint8 * len(data)).from_buffer(data)
    return data, c.cast(c.byref(view, 1), P)


def pair(item):
    data, pointer = item
    return pointer, len(data) - 2


def verify(args, name, archive):
    folder = args.cache / "row-abi" / name
    folder.mkdir(parents=True, exist_ok=True)
    library = folder / "rows.so"
    subprocess.run([args.cc, "-shared", archive.parent / "vive_rgb10_decode_row.o",
                    archive.parent / "vive_rgb10_encode_row.o", "-o", library], check=True)
    impl = c.CDLL(str(library))
    decode, encode = impl.vive_rgb10_decode_row, impl.vive_rgb10_encode_row
    decode.argtypes, decode.restype = [P, N] * 4 + [U] * 6, c.c_bool
    encode.argtypes, encode.restype = [P, N] * 4 + [U] * 3, c.c_bool
    admitted = refused = 0
    for width in (0, 1, 9, 65):
        pixels = [((i + 1) * 0x9e3779b9) & 0xffffffff for i in range(width)]
        for big in (0, 1):
            order = "big" if big else "little"
            wire = span(b"".join(x.to_bytes(4, order) for x in pixels))
            for host in (0, 1):
                endian = "big" if host else "little"
                for shifts in ((20, 10, 0), (22, 12, 2), (0, 10, 20), (65, 37, 0xffffffffffffffff)):
                    outputs = [span(bytes([0xcc]) * (width * 2)) for _ in shifts]
                    ok = decode(*pair(wire), *pair(outputs[0]), *pair(outputs[1]), *pair(outputs[2]),
                                width, big, host, *shifts)
                    gold = [b"\xa5" + b"".join(((x >> (shift & 63)) & 1023).to_bytes(2, endian)
                                               for x in pixels) + b"\x5a" for shift in shifts]
                    if not ok or [bytes(v[0]) for v in outputs] != gold: raise RuntimeError((name, width, shifts))
                    admitted += 1
        samples = [[(65519 * plane + 1019 * i + 31817) & 0xffff for i in range(width)] for plane in range(3)]
        for host in (0, 1):
            source = [span(b"".join(x.to_bytes(2, "big" if host else "little") for x in plane)) for plane in samples]
            for kind in (0, 1, 2, 19):
                dst = span(b"\xcc" * (width * 4))
                ok = encode(*pair(source[0]), *pair(source[1]), *pair(source[2]), *pair(dst), width, kind, host)
                shift = 0 if kind == 0 else 2
                gold = b"\xa5" + b"".join((((r << 20 | g << 10 | b) << shift) & 0xffffffff).to_bytes(
                    4, "little" if kind == 2 else "big") for r, g, b in zip(*samples)) + b"\x5a"
                if not ok or bytes(dst[0]) != gold: raise RuntimeError((name, width, kind, host))
                admitted += 1
    src = span(b"\0" * 8)
    out = [span(b"\xcc" * 4) for _ in range(3)]
    target = span(b"\xaa" * 8)
    for width, length, alias in ((0x80000000, 8, False), (2, 7, False), (2, 8, True)):
        rd = pair(src) if alias else pair(out[0])
        if decode(src[1], length, *rd, *pair(out[1]), *pair(out[2]), width, 1, 0, 20, 10, 0):
            raise RuntimeError((name, "decode refusal", width, length, alias))
        dest = src[1] if alias else target[1]
        red = (src[1], 4) if alias else pair(out[0])
        if encode(*red, *pair(out[1]), *pair(out[2]), dest, length, width, 0, 0):
            raise RuntimeError((name, "encode refusal", width, length, alias))
        refused += 2
    if bytes(src[0]) != b"\xa5" + bytes(8) + b"\x5a" or bytes(target[0]) != b"\xa5" + b"\xaa" * 8 + b"\x5a":
        raise RuntimeError(f"{name} changed a wire on refusal")
    if any(bytes(item[0]) != b"\xa5" + b"\xcc" * 4 + b"\x5a" for item in out):
        raise RuntimeError(f"{name} changed an output on refusal")
    return {"arm": name, "complete_row_outputs": admitted, "refusals": refused,
            "source_and_destination_offset": 1}
