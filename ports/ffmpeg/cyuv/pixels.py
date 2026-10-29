"""Reconstruct the logical Y/U/V planes directly from an AVI video packet."""

FILMS = {
    "cyuv": ("cyuv/cyuv.avi", 176, 144, 150),
    "aura": ("auravision/SOUVIDEO.AVI", 160, 120, 24),
}


def packet_bytes(probe_output):
    stream, = probe_output["streams"]
    packets = []
    for item in probe_output["packets"]:
        # FFprobe's hex dump puts the ASCII column after 16 data bytes.
        data = b"".join(bytes.fromhex(line.split(":", 1)[1][1:40])
                        for line in item["data"].splitlines() if line)
        assert len(data) == int(item["size"])
        packets.append(data)
    return stream, packets


def pixels(codec, width, height, packet):
    if len(packet) == width * height * 2:
        stride = 2 * width
        return b"".join(packet[y * stride:(y + 1) * stride] for y in reversed(range(height)))

    groups = width // 4
    assert len(packet) == 48 + height * groups * 3 and width % 4 == 0
    tables = memoryview(packet)[:48].cast("b")
    y_table = tables[16:32] if codec == "aura" else tables[:16]
    u_table = tables[32:48] if codec == "aura" else tables[16:32]
    v_table = tables[32:48]
    y_plane, u_plane, v_plane = bytearray(), bytearray(), bytearray()
    at = 48
    for _ in range(height):
        y = u = v = 0
        for x in range(groups):
            first, second, third = packet[at:at + 3]
            at += 3
            if x == 0:
                y, u, v = (first & 15) << 4, first & 240, second & 240
            else:
                y = (y + y_table[first & 15]) & 255
                u = (u + u_table[first >> 4]) & 255
                v = (v + v_table[second >> 4]) & 255
            u_plane.append(u)
            v_plane.append(v)
            y_plane.append(y)
            for index in (second & 15, third & 15, third >> 4):
                y = (y + y_table[index]) & 255
                y_plane.append(y)
    return bytes(y_plane + u_plane + v_plane)
