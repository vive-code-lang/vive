"""Compare RAW edge tiles with independently decoded power-of-two tiles."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def client(build, output):
    args = client_link(build)
    args[args.index("-o") + 1] = output
    args[1:1] = ["-I.", "-Isrc", HERE / "packet.c"]
    subprocess.run(args, cwd=build, check=True)
    return output


def codeword(value, book):
    switch, exponent, rice = book >> 8, book >> 4 & 15, book & 15
    threshold = (switch + 1) << rice
    if value < threshold:
        quotient, suffix = divmod(value, 1 << rice)
        return format((1 << rice) + suffix, f"0{quotient + rice + 1}b")
    bits = value - threshold + (1 << exponent)
    zeros = bits.bit_length() - exponent + switch
    return format(bits, f"0{2 * zeros + exponent - switch}b")


def component(blocks, seed):
    # Give each Bayer component its own DC. The first AC frequency has
    # alternating signs across blocks, making interleaving observable.
    bits = codeword(2 * (100 + 17 * seed), 700)
    for n in range(1, blocks):
        bits += codeword(0, 100 if n == 1 else 16)
    bits += codeword(blocks, 66)
    for n in range(blocks):
        bits += codeword(24, 49 if n == 0 else 0x244) + str((seed + n) & 1)
    bits += codeword(62 * blocks - 1, 0)
    bits += "0" * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, "big")


def tile(blocks, seed):
    planes = [component(blocks, 4 * seed + i) for i in range(4)]
    return struct.pack(">BBHHH", 64, 18, *map(len, planes[:3])) + b"".join(planes)


def frame(width, height, exponent, tiles, tail=b""):
    header = bytearray(80)
    header[4:8] = b"prrf"
    struct.pack_into(">HBB4sHH", header, 8, 72, 0, 1, b"atm0", width, height)
    struct.pack_into(">H", header, 78, exponent << 1)
    packet = header + b"".join(struct.pack(">H", len(t)) for t in tiles) + b"".join(tiles) + tail
    struct.pack_into(">I", packet, 0, len(packet))
    return packet


def tile_widths(macroblocks, exponent):
    count, remainder = divmod(macroblocks, 1 << exponent)
    return [1 << exponent] * count + [1 << i for i in reversed(range(exponent)) if remainder & (1 << i)]


def decode(client, packet_path, packet):
    packet_path.write_bytes(packet)
    return subprocess.check_output([client, packet_path])


def compare_edges(stock, vive, work):
    cases = []
    for width in [16 * n for n in range(1, 17)] + [46, 258, 578]:
        height, exponent = 30, 4
        widths = tile_widths((width + 15) // 16, exponent)
        sizes = widths * 2
        tiles = [tile(blocks, i) for i, blocks in enumerate(sizes)]
        isolated = []
        for i, (blocks, payload) in enumerate(zip(sizes, tiles)):
            # The reader may look into the next tile. Preserve the same
            # following bytes when decoding this tile on its own.
            tail = b"".join(tiles[i + 1:])[:64]
            packet = frame(16 * blocks, 16, blocks.bit_length() - 1, [payload], tail)
            output = decode(stock, work / "isolated.prrf", packet)
            if len(output) != 16 * 16 * blocks * 2:
                raise ValueError(f"short reference tile {i} at width {width}")
            isolated.append(output)
        expected = bytearray()
        for y in range(height):
            row, line = divmod(y, 16)
            start = row * len(widths)
            parts = [isolated[start + i][line * b * 32:(line + 1) * b * 32]
                     for i, b in enumerate(widths)]
            expected.extend(b"".join(parts)[:2 * width])
        packet = frame(width, height, exponent, tiles)
        output = decode(vive, work / "row.prrf", packet)
        if output != expected:
            raise ValueError(f"edge layout differs at width {width} for tile groups {widths}")
        cases.append(dict(width=width, height=height, blocks=widths, bytes=len(output)))
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--camera-packet", type=Path, help="also compare one complete aprn packet")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    stock = client(args.stock.resolve(), work / "stock-packet")
    vive = client(args.vive.resolve(), work / "vive-packet")
    result = {"edges": compare_edges(stock, vive, work)}
    if args.camera_packet:
        stock_pixels, vive_pixels = (subprocess.check_output([exe, args.camera_packet])
                                     for exe in (stock, vive))
        if not stock_pixels or stock_pixels != vive_pixels:
            raise ValueError("camera pixels differ")
        result["camera_bayer_bytes"] = len(vive_pixels)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
