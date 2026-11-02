"""Independent pixel and packet arithmetic from the retained CLJR program receiver."""

def decode(packet, width, height):
    groups = (width + 3) // 4
    if len(packet) < 4 * groups * height:
        return None
    y = bytearray(width * height)
    u = bytearray(groups * height)
    v = bytearray(groups * height)
    for i in range(groups * height):
        word = int.from_bytes(packet[4*i:4*i+4], 'big')
        offset = (i // groups) * width + 4 * (i % groups)
        for j in range(min(4, width - 4 * (i % groups))):
            code = (word >> (12 + 5*j)) & 31
            y[offset+j] = (code << 3) | (code >> 2)
        u[i] = ((word >> 6) & 63) << 2
        v[i] = (word & 63) << 2
    return y + u + v


def encode(frame, width, height, mode, number):
    groups = (width + 3) // 4
    chroma = groups * height
    ysize = width * height
    assert len(frame) == ysize + 2 * chroma
    state = number
    wire = bytearray()
    ordered = ((0x10400000, 0x104f0000), (0xcb2a0000, 0xcb250000))
    for i in range(chroma):
        row, col = divmod(i, groups)
        state = (0x492a0000 if mode == 0 else ((1664525*state + 1013904223) & 0xffffffff) if mode == 1 else ordered[row % 2][col % 2])
        word = 0
        for j in (3, 2, 1, 0):
            index = 4 * col + j
            pixel = frame[row * width + index] if index < width else 0
            word = (word << 5) | ((249 * (pixel + ((state >> (20 + 3*j)) & 7))) // 2048)
        for plane, shift in ((0, 18), (1, 16)):
            sample = frame[ysize + plane*chroma + i]
            word = (word << 6) | ((253 * (sample + ((state >> shift) & 3))) // 1024)
        wire.extend(word.to_bytes(4, 'big'))
    return bytes(wire)
