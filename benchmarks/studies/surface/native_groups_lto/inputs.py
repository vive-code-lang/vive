"""Independent caller inputs and result oracle for the native group comparison."""
from bisect import bisect_left, bisect_right
import struct

MASK = (1 << 64) - 1
INITIAL = 1469598103934665603
PRIME = 1099511628211


def mix(digest, word):
    return ((digest ^ word) * PRIME) & MASK


def leb(value):
    encoded = bytearray()
    while value >= 128:
        encoded.append(128 | (value & 127))
        value >>= 7
    encoded.append(value)
    return encoded


def obu(kind, length, extension, fill):
    flags = 2 | (kind << 3) | (4 if extension else 0)
    return bytes([flags]) + (b'\0' if extension else b'') + leb(length) + bytes([fill]) * length


def held_media():
    metadata = [0, 1, 126, 127, 128]
    frames = [0, 7, 127, 128, 511, 16384]
    for index in range(4096):
        yield b''.join([obu(2, 0, False, 0), obu(5, metadata[index % len(metadata)], bool(index & 1), 0x35),
                        obu(6, frames[index % len(frames)], bool(index & 2), 0x76)])


def original_media(root):
    data = (root / 'benchmarks/studies/ffmpeg/reservation_products/formats/av1/r210-source.ivf').read_bytes()
    pos = 32
    for timestamp, size in [(0, 874), (512, 112), (1024, 110)]:
        if struct.unpack_from('<IQ', data, pos) != (size, timestamp):
            raise ValueError('unexpected registered IVF packet')
        pos += 12
        yield data[pos:pos + size]
        pos += size
    if pos != len(data):
        raise ValueError('unconsumed IVF data')


def packet_rows(packet):
    pos = 0
    while pos < len(packet):
        start = pos
        byte = packet[pos]
        pos += 2 if byte & 4 else 1
        length = 0
        shift = 0
        while True:
            field = packet[pos]
            length |= (field & 127) << shift
            pos += 1
            if field < 128:
                break
            shift += 7
        pos += length
        yield pos - start, length, (byte >> 3) & 15
    if pos != len(packet):
        raise ValueError('partial OBU in registered packet')


def media_input(directory, name, packets):
    digest, calls, byte_count = INITIAL, 0, 0
    with (directory / name).open('wb') as f:
        for packet in packets:
            f.write(struct.pack('<I', len(packet)))
            f.write(packet)
            byte_count += len(packet)
            for row in packet_rows(packet):
                for word in row:
                    digest = mix(digest, word)
                calls += 1
    return dict(name=name, digest=digest, calls=calls, payload_bytes=byte_count)


def search_input(directory, name, table, requests):
    digest = INITIAL
    requests = list(requests)
    with (directory / name).open('wb') as f:
        f.write(struct.pack('<QQ', len(table), len(requests)))
        f.write(struct.pack(f'<{len(table)}Q', *table))
        for begin, end, key in requests:
            lower = bisect_left(table, key, begin, end) - begin
            upper = bisect_right(table, key, begin, end) - begin
            for word in (int(lower != upper), lower, upper, lower, upper):
                digest = mix(digest, word)
            f.write(struct.pack('<QQQ', begin, end, key))
    return dict(name=name, digest=digest, calls=len(requests) * 3,
                query_count=len(requests), table_words=len(table))


def held_search(directory, count):
    table = [23 * (i // 11) ** 2 for i in range(count)]
    table[:16] = [0] * 16
    table[-16:] = [MASK] * 16
    def queries():
        for i in range(4096):
            begin, end = [(0, count), (1, count - 1), (8, 8), (count // 4, 3 * count // 4)][i % 4]
            index = (i * 137 + i // 7) % count
            key = [0, MASK, table[index], (table[index] + 1) & MASK, table[index]][i % 5]
            yield begin, end, key
    return search_input(directory, f'held-{count}.queries', table, queries())


def materialize(root, directory):
    directory.mkdir()
    media = [media_input(directory, 'original.obus', original_media(root)),
             media_input(directory, 'held.obus', held_media())]
    search = [held_search(directory, n) for n in (1024, 16384)]
    return dict(media=media, search=search)
