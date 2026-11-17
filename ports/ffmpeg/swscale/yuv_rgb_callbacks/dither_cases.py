"""Exercise unscaled low-bit YUV writers, including each partial dither group."""

def dither_cases(byte_order="le"):
    words = tuple(name + byte_order for name in ("rgb444", "bgr444", "rgb555", "bgr555", "rgb565", "bgr565"))
    for source in ("yuv420p", "yuv422p", "yuva420p"):
        for target in ("monob", "rgb4", "bgr4", "rgb4_byte", "bgr4_byte", "rgb8", "bgr8",
                       *words):
            for width in (1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 16, 17, 31, 32):
                for padding, src_sign, dst_sign in ((0, 0, 0), (11, 7, 1), (23, 2, 1)):
                    for split, bottom in ((0, 0), (2, 0), (2, 1)):
                        yield source, target, width, 10, src_sign, dst_sign, padding, split, bottom, width, 10, 4
                    if source == "yuv422p" and width <= 8:
                        yield source, target, width, 10, src_sign, dst_sign, padding, 1, 0, width, 10, 4
            for full, bottom in ((0, 0), (1, 1)):
                yield (source, target, 23, 18, 5, 1, 13, -2, bottom, 23, 18, 4,
                       full, 1, -1, 0, 105000, 141234, 26000, 53300)
