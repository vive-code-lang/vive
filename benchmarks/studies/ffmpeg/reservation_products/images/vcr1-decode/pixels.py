"""Independently reconstruct the original ATI VCR1 YUV410P planes."""


def decode(packet, width, height):
    required = 32 + height + width * height * 5 // 8
    if len(packet) < required:
        return None
    delta = packet[:32:2]
    luma = bytearray(width * height)
    cb = bytearray(width * height // 16)
    cr = bytearray(len(cb))
    index = 32
    for band in range(height // 4):
        origins = packet[index:index + 4]
        index += 4
        for phase, seed in enumerate(origins):
            at = (4 * band + phase) * width
            n = 4 if phase == 0 else 8
            running = seed
            for x in range(0, width, n):
                a, b, c, d = packet[index:index + 4]
                index += 4
                if phase == 0:
                    cb[band * (width // 4) + x // 4] = d
                    cr[band * (width // 4) + x // 4] = b
                    pairs = (c, a)
                else:
                    pairs = (c, d, a, b)
                for j, value in enumerate(pairs):
                    for lane, code in enumerate((value & 15, value >> 4)):
                        where = x + 2 * j + lane
                        if where:
                            running = (running + delta[code]) & 255
                        luma[at + where] = running
    assert index == required
    return luma + cb + cr
