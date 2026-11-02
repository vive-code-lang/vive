"""Decode WNV1 with the complete FFmpeg canonical code lengths as a reference table."""

LENGTHS = ((7,1),(8,3),(6,3),(9,4),(5,4),(10,5),(4,5),(11,6),
           (3,6),(12,7),(2,7),(13,8),(1,8),(14,9),(0,9),(15,8))


def codebook():
    table = [None] * 512
    running = 0
    for symbol, length in LENGTHS:
        prefix = running >> (32 - length)
        key = int(f"{prefix:0{length}b}"[::-1], 2)
        for tail in range(key, 512, 1 << length):
            assert table[tail] is None
            table[tail] = (symbol - 7, length)
        running += 1 << (32 - length)
    assert running == 1 << 32 and all(v is not None for v in table)
    return table


LOOKUP = codebook()


def pixels(packet, width, height, untouched=0xa5, *, invert_positive=False):
    assert width > 1 and height > 0
    pairs = width // 2
    assert len(packet) >= 8 + height * pairs // 8
    encoded = memoryview(packet)[8:]
    bit = 0
    stop = len(encoded)*8 + 8
    shift = min(4, max(1, 8 - (packet[2] >> 4)))

    def peek(position):
        byte = position // 8
        return int.from_bytes(encoded[byte:byte+3], 'little') >> (position % 8)

    def step(previous):
        nonlocal bit
        symbol, used = LOOKUP[peek(bit) & 511]
        bit = min(bit+used,stop)
        if symbol == 8:
            width = 8-shift
            value = (peek(bit) & ((1 << width)-1)) << shift
            bit = min(bit+width,stop)
            return value
        if invert_positive and symbol > 0:
            symbol = -symbol
        return (previous+(symbol << shift)) % 256

    y = u = v = 0
    y_plane = bytearray([untouched]) * (width*height)
    chroma_pitch = (width+1)//2
    u_plane = bytearray([untouched]) * (chroma_pitch*height)
    v_plane = bytearray([untouched]) * (chroma_pitch*height)
    for line in range(height):
        for pair in range(pairs):
            y = y_plane[line*width+2*pair] = step(y)
            u = u_plane[line*chroma_pitch+pair] = step(u)
            y = y_plane[line*width+2*pair+1] = step(y)
            v = v_plane[line*chroma_pitch+pair] = step(v)
    return bytes(y_plane+u_plane+v_plane), bit
