"""Check fused, split and refusing Sobel pixel maps against stock pixels."""
import ctypes as ct

from runner import CORE, Fixture, Frame, run
from benchmarks.cases.ports.ffmpeg.video.sobel_rows.source import write_source


def sobel_frames():
    for n in (0, 1, 15, 16, 17, 31, 32, 33):
        # A flat top/middle and a bottom row of threes gives magnitude exactly 12.
        rows = bytes(n + 2), bytes(n + 2), bytes([3]) * (n + 2)
        dst = bytes([173]) * n
        for name, rounded in (("sobel_byte", 1), ("sobel_icl", 0)):
            # The rounded product cancels to 1. The fused result is 1 - 2^-21.
            yield Frame(name, rows, dst, (0, 1, 2, 0x3f800001, 0xc1300002),
                        True, bytes([rounded]) * n)
        for bias in (0xbf800000, 0x7fc12345, 0x7f800000):
            # FFmpeg saturates an indefinite conversion on full unsigned groups
            # and maps it to zero in the signed scalar tail.
            bulk = n // 16 * 16
            yield Frame("sobel_icl", rows, dst, (0, 1, 2, 0, bias),
                        True, bytes([255]) * bulk + bytes(n - bulk))
    n = 33
    dst = bytes([173]) * n
    for short_view in range(3):
        rows = [bytes(n + 2), bytes(n + 2), bytes([3]) * (n + 2)]
        rows[short_view] = rows[short_view][:19]
        yield Frame("sobel_icl", tuple(rows), dst, (0, 1, 2, 0, 0xbf800000),
                    False, bytes([255]) * 17 + dst[17:])
    rows = (bytes(n + 2),) * 3
    for words in ((2**64 - 1, 1, 2, 0, 0), (0, 1, 2, 2**32, 0)):
        yield Frame("sobel_icl", rows, dst, words, False, dst)


def check_overlap(image):
    # The public byte-loan adapter rejects overlap before any store.
    call = image.vive_test_sobel_icl
    a, b, c = (ct.create_string_buffer(bytes([3]) * 35) for _ in range(3))
    before = a.raw
    assert not call(a, 35, b, 35, c, 35, ct.byref(a, 1), 33, 0, 1, 2, 0, 0)
    assert a.raw == before


def fixture(work):
    sobel = write_source(CORE.parent, work)
    # The checked helpers keep their source bodies but get independent names.
    sobel.write_text(sobel.read_text().replace("sobel_clip", "pack_result")
                     .replace("sobel_pixel", "edge_magnitude"))
    return Fixture(sobel, list(sobel_frames()), probe=check_overlap)


if __name__ == "__main__":
    run(fixture)
