"""Independent plane reconstruction from the original Aura 2 qualification."""
def pixels(packet, width, height, *, table_start=16):
    assert len(packet) == 48 + width * height
    deltas = memoryview(packet)[table_start:table_start+16].cast("b")
    y_plane, u_plane, v_plane = bytearray(), bytearray(), bytearray()
    for line in range(height):
        start = 48 + width * line
        for x in range(0, width, 2):
            a, b = packet[start+x:start+x+2]
            if x == 0:
                u, y, v = a & 240, (a & 15) << 4, b & 240
            else:
                u = (u + deltas[a >> 4]) % 256
                y = (y + deltas[a & 15]) % 256
                v = (v + deltas[b >> 4]) % 256
            u_plane.append(u)
            v_plane.append(v)
            y_plane.append(y)
            y = (y + deltas[b & 15]) % 256
            y_plane.append(y)
    return bytes(y_plane + u_plane + v_plane)

