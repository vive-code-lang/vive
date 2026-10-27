"""Predict selected B-picture luma samples directly from the generated PCM anchors."""
from h264_mc_chroma import fixtures

WEIGHTS = (1, -5, 20, 20, -5, 1)


def quarter(px, py, dx, dy, depth, anchor, group):
    x, hx = divmod(4 * px + dx, 4)
    y, vy = divmod(4 * py + dy, 4)
    limit = (1 << depth) - 1

    def pixel(col, row):
        col = min(max(0, col), fixtures.WIDTH - 1)
        row = min(max(0, row), fixtures.HEIGHT - 1)
        return fixtures.sample(col, row, 0, anchor, depth, group)

    def rounded(total, bits):
        return min(limit, max(0, (total + (1 << (bits - 1))) >> bits))

    def horizontal(row):
        return sum(w * pixel(x + k - 2, row) for k, w in enumerate(WEIGHTS))

    def vertical(col):
        return sum(w * pixel(col, y + k - 2) for k, w in enumerate(WEIGHTS))

    # The 4x4 quarter-pixel grid interpolates between these integer and
    # half-sample positions. Diagonal filtering has a single final rounding.
    g, h, m = pixel(x, y), pixel(x + 1, y), pixel(x, y + 1)
    b, s = (rounded(horizontal(row), 5) for row in (y, y + 1))
    v, w = (rounded(vertical(col), 5) for col in (x, x + 1))
    j = rounded(sum(weight * horizontal(y + k - 2) for k, weight in enumerate(WEIGHTS)), 10)
    left, right = (
        ((g, g), (g, b), (b, b), (b, h)),
        ((g, v), (b, v), (b, j), (b, w)),
        ((v, v), (v, j), (j, j), (j, w)),
        ((v, m), (v, s), (j, s), (s, w)),
    )[vy][hx]
    return (left + right + 1) >> 1


def check_luma(raw, depth, groups, frame_bytes):
    unit = 1 + (depth > 8)
    count = 0
    for g in range(groups):
        for mb in range(fixtures.WIDTH * fixtures.HEIGHT // 256):
            side = (16, 8, 4)[mb % 3]
            ox = 16 * (mb % (fixtures.WIDTH // 16))
            oy = 16 * (mb // (fixtures.WIDTH // 16))
            for xx, yy in ((0, 0), (side-1, 0), (0, side-1), (side-1, side-1), (side//2, side//2)):
                x, y = ox + xx, oy + yy
                refs = []
                for anchor in (0, 1):
                    phase = fixtures.phase(g, mb, anchor)
                    refs.append(quarter(x, y, phase & 7, phase >> 3, depth, anchor, g))
                expected = (sum(refs) + 1) >> 1
                at = (3*g + 1) * frame_bytes + (y*fixtures.WIDTH + x)*unit
                actual = int.from_bytes(raw[at:at+unit], "little")
                assert actual == expected, (depth, g, mb, x, y, refs, actual, expected)
                count += 1
    return count
