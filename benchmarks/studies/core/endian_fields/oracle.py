"""Independent digest for the 256 real media inputs and their refusal sentinels."""
U64 = (1 << 64) - 1
SENTINEL = 0xFEDCBA9876543210


def expected_digest(name, mode, calls):
    state = bytes([1, 35, 69, 103, 137, 171, 205, 239,
                   254, 220, 186, 152, 118, 84, 50, 16]) + bytes(72)
    values = []
    for k in range(256):
        i = (173 * k) & 255
        selected = (i * 173 % 251) % 3 if mode == 3 else mode
        valid = selected != 1 if name == "md5_init" else selected == 0
        first = second = SENTINEL
        extra = 0
        if valid and name == "wav_stream_start":
            first = U64 if i % 7 == 0 else 12 + i * 23
        elif valid and name == "png_file_header":
            first, second = 1 + i % 109, 1 + i % 81
        elif name == "md5_init":
            first = 88 if valid else SENTINEL
            extra = state[i % 88] if valid else 0xA5
        values.append((first + (second << 1) + valid + extra) & U64)
    return ((calls // 256) * sum(values) + sum(values[:calls % 256])) & U64
