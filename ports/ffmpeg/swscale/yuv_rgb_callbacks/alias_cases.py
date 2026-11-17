"""Compare whole shared allocations after selected forward color callbacks."""
from itertools import product
import subprocess
from tempfile import TemporaryFile

# The geometries distinguish a scalar chroma pair, a complete SIMD block,
# partial LoongArch blocks and the last monochrome byte.
FORMATS = (
    ("yuv420p", "rgb24"), ("yuv422p", "bgr24"), ("yuva420p", "argb"),
    ("yuv420p", "rgba"), ("yuv420p", "bgr48be"), ("yuv422p", "gbrp"),
    ("nv12", "rgba"), ("nv21", "gbrp"), ("yuv420p", "monob"),
    ("yuv420p", "rgb4"), ("yuv422p", "bgr4_byte"), ("yuv420p", "rgb8"),
)


def compare_aliases(stock, vive, cpus, word_order, runner=()):
    formats = (*FORMATS, ("yuv420p", "rgb565" + word_order),
               ("yuv422p", "rgb555" + word_order), ("yuv420p", "rgb444" + word_order))
    cells = [(src, dst, w, h, layout, flip)
             for src, dst in formats for w, h in ((14, 4), (16, 6), (30, 8))
             for layout, flip in ((1, 0), (2, 15), (3, 0), (4, 5), (9, 2),
                                  (10, 7), (12, 0), (13, 15))]
    request = "".join(" ".join(map(str, cell)) + "\n" for cell in cells).encode()
    count, record_size = 0, 4 + 16384
    for cpu in cpus:
        for sliced, controls in (("0", "0"), ("2", "1")):
            with TemporaryFile() as expected, TemporaryFile() as actual:
                for exe, output in ((stock, expected), (vive, actual)):
                    subprocess.run([*runner, exe, cpu, "cases", "backed", sliced, controls],
                                   input=request, stdout=output, check=True)
                    output.seek(0)
                for cell in cells:
                    a, b = expected.read(record_size), actual.read(record_size)
                    if len(a) != record_size or len(b) != record_size:
                        raise ValueError(f"short allocation for {cell}, CPU {cpu}")
                    if a != b:
                        index = next(i for i, (x, y) in enumerate(zip(a, b)) if x != y)
                        raise ValueError(f"{cell}, CPU {cpu}, slice {sliced}, controls {controls}, "
                                         f"record byte {index}: stock {a[index]}, Surface {b[index]}")
                    count += 1
    # With a reversed tight pitch, an SSSE3 spill can reach chroma read by
    # the next row. A raw slice promises only the visible destination bytes.
    request = "".join(f"yuv422p rgb{depth}{word_order} 7 6 9 15\n" for depth in (555, 565)).encode()
    for cpu, sliced in product(cpus, ("0", "2")):
        args = [cpu, "cases", "raw-visible", sliced, "0"]
        a, b = (subprocess.check_output([*runner, exe, *args], input=request) for exe in (stock, vive))
        if a != b or len(a) != 2 * record_size:
            raise ValueError(f"raw source overlap, CPU {cpu}, slice {sliced}")
        count += 2
    return count
