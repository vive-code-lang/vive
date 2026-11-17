"""AArch64 unscaled NV12/NV21 RGB stores, their row padding and slice origins."""


def cases():
    for source in ("nv12", "nv21"):
        for packed in ("rgb24", "bgr24", "rgba", "bgra", "argb", "abgr", "rgb0", "0bgr"):
            for width in (16, 32, 17):
                for src_signs, dst_signs, pad in ((0, 0, 0), (1, 1, 7), (2, 1, 32), (3, 0, 7)):
                    for split, bottom in ((0, 0), (2, 0), (2, 1)):
                        yield source, packed, width, 6, src_signs, dst_signs, pad, split, bottom, width, 6, 4
        for full in (0, 1):
            yield source, "bgra", 32, 6, 2, 1, 7, 2, 1, 32, 6, 4, full, 1
