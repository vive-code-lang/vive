"""GBRP slice records with independent source and destination plane strides."""


def cases():
    for source in ("yuv420p", "yuv422p", "yuva420p", "nv12", "nv21"):
        for width in (1, 7, 16, 17, 24, 31, 32, 37):
            for padding in (0, 7, 32):
                for src_signs, dst_signs in ((0, 0), (5, 3), (2, 5), (7, 7)):
                    for split, bottom in ((0, 0), (2, 0), (2, 1)):
                        yield source, "gbrp", width, 6, src_signs, dst_signs, padding, split, bottom, width, 6, 4
    for width in (8, 16):
        for bottom in (0, 1):
            yield "yuv422p", "gbrp", width, 6, 2, 5, 7, 1, bottom, width, 6, 4
