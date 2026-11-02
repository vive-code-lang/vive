"""Decode the original LOCO plane order and adaptive Rice stream into dense native frame bytes."""
import struct


class RicePlane:
    def __init__(self, payload, lossy):
        self.payload = payload
        self.lossy = lossy
        self.position = 0
        self.total = 8
        self.count = 1
        self.save = self.run = self.pending = 0

    def bit(self):
        pos = self.position
        if pos >= len(self.payload) * 8:
            raise ValueError('short Rice code')
        self.position += 1
        return (self.payload[pos // 8] >> (7 - pos % 8)) & 1

    def code(self, k):
        quotient = 0
        while self.bit() == 0:
            quotient += 1
        value = quotient
        for _ in range(k):
            value = (value << 1) | self.bit()
        return value

    def residual(self):
        if self.run:
            self.run -= 1
            value = 0
        else:
            k = 0
            while self.total > self.count << k and k < 9:
                k += 1
            value = self.code(k)
            if value:
                if self.pending:
                    self.save += self.pending if self.pending > 2 else -3
                    self.pending = 0
            elif self.save >= 0:
                self.run = self.code(2)
                self.save += self.run + 1 if self.run > 1 else -3
            else:
                self.pending += 1
        self.total += (value + 1) // 2
        self.count += 1
        if self.count == 16:
            self.total //= 2
            self.count //= 2
        if value == 0:
            return 0
        return ((value >> 1) + self.lossy) ^ -(value & 1)


def restore_plane(data, width, height, lossy, rotate):
    reader = RicePlane(data, lossy)
    width, height = max(1, width), max(1, height)
    rows = []
    for line in range(height):
        row = bytearray()
        for col in range(width):
            if line and col:
                left, top = row[-1], rows[-1][col]
                projected = top + left - rows[-1][col-1]
                prediction = sorted((left, top, projected))[1]
            elif line:
                prediction = rows[-1][0]
            elif col:
                prediction = row[-1]
            else:
                prediction = 128
            row.append((prediction + reader.residual()) & 255)
        rows.append(row)
    if rotate:
        for line in range(1, min(width + 1, height)):
            rows[line][:width-line] = rows[line][line:]
            if line + 1 < height:
                rows[line][width-line:] = rows[line+1][:line]
    return rows, (reader.position + 7) // 8


def pixels(packet, extradata, width, height):
    version, mode, lossy = struct.unpack_from('<IiI', extradata)
    lossy = 0 if version == 1 else lossy
    if lossy > 65536:
        raise ValueError('invalid LOCO lossy setting')
    if mode in (-1, 1, 2):
        order, chroma, rgb, rotate = (0, 1, 2), (2, 1), False, False
    elif mode in (-4, 5):
        order, chroma, rgb, rotate = (0, 2, 1), (2, 2), False, False
    elif mode in (-2, 3):
        order, chroma, rgb, rotate = (1, 0, 2), (1, 1), True, bool(width & 1)
    elif mode in (-3, 4):
        order, chroma, rgb, rotate = (1, 0, 2, 3), (1, 1), True, False
    else:
        raise ValueError('unknown LOCO mode')
    at = 0
    planes = {}
    ends = []
    for plane in order:
        w, h = (width, height) if plane == 0 else (width // chroma[0], height // chroma[1])
        rows, used = restore_plane(memoryview(packet)[at:], w, h, lossy, rotate)
        at += used
        planes[plane] = b''.join(reversed(rows) if rgb else rows)
        ends.append(at)
    return b''.join(planes[i] for i in range(len(order))), ends
