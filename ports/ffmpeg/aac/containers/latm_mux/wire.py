"""Read the single-layer, variable-length AudioMuxElements produced by the muxer."""


def frames(wire):
    pos = 0
    while pos < len(wire):
        header = int.from_bytes(wire[pos:pos + 3], "big")
        if header >> 13 != 0x2b7:
            raise ValueError(f"LOAS sync lost at {pos}")
        start = pos + 3
        pos = start + (header & 0x1fff)
        if pos > len(wire):
            raise ValueError("short LOAS frame")
        yield wire[start:pos]


def als_units(wire, config_size):
    config = None
    for element in frames(wire):
        value = int.from_bytes(element, "big")
        left = len(element) * 8

        def take(width):
            nonlocal left
            left -= width
            if left < 0:
                raise ValueError("truncated AudioMuxElement")
            return (value >> left) & ((1 << width) - 1)

        refresh = take(1) == 0
        if refresh:
            if take(15) != 0x2000:
                raise ValueError("unexpected stream topology")
            config = take(8 * config_size).to_bytes(config_size, "big")
            if take(13) != 0x3fc:
                raise ValueError("unexpected frame length, fullness or trailing configuration")
        if config is None:
            raise ValueError("missing initial ALS configuration")
        size = 0
        while True:
            part = take(8)
            size += part
            if part != 255:
                break
        packet = take(8 * size).to_bytes(size, "big")
        if left > 7 or take(left):
            raise ValueError("unexpected bits after payload")
        yield refresh, config, packet
