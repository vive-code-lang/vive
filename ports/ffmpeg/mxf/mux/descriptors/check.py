"""Compare complete MXF descriptors through FFmpeg's public muxers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from mxf.mux.check import compare


def cases(samples):
    def raw(codec, pixel, *extra):
        return ["-f", "lavfi", "-i", "testsrc2=size=118x82:rate=25",
                "-frames:v", "4", "-c:v", codec, "-pix_fmt", pixel, "-threads:v", "1", *extra]

    def remux(name, *extra):
        return ["-i", samples / name, "-map", "0:v:0", "-an", "-c", "copy", "-strict", "unofficial", *extra]

    return [
        ("FFV1 RGB v3", "mxf", raw("ffv1", "bgr0", "-level", "3"), True),
        ("FFV1 v1", "mxf", raw("ffv1", "yuv420p", "-level", "1"), True),
        ("FFV1 12-bit", "mxf_opatom", raw("ffv1", "yuv444p12le", "-level", "3"), True),
        ("JPEG2000 tiles", "mxf", raw("jpeg2000", "yuv422p", "-tile_width", "32", "-tile_height", "40"), True),
        ("JPEG2000 RGB 16-bit", "mxf", raw("jpeg2000", "rgb48le", "-format", "j2k"), True),
        ("JPEG2000 gray", "mxf_opatom", raw("jpeg2000", "gray", "-format", "j2k"), True),
        ("AVC", "mxf", remux("h264/crew_cif_timecode-2.h264", "-frames:v", "16"), True),
        ("AVC long GOP trailer refusal", "mxf", remux("h264/crew_cif_timecode-2.h264"), False),
        ("AVC 10-bit", "mxf_opatom", remux("h264-high-depth/normal-10.h264"), True),
        ("DNxHD", "mxf", remux("dnxhd/dnxhd100_cid1260.mov"), True),
        ("DNxHR 444", "mxf_opatom", remux("dnxhd/dnxhr444_cid1270.mov"), True),
        ("DNxHR 12-bit", "mxf", remux("dnxhd/dnxhr_cid1271_12bit.mov"), True),
        ("HDR picture", "mxf", remux("mxf/Meridian-Apple_ProResProxy-HDR10.mxf"), True),
        ("SMPTE 436M ancillary track", "mxf",
         ["-f", "lavfi", "-i", "testsrc2=size=96x64:rate=25", "-i", samples / "sub/witch.scc",
          "-map", "0:v:0", "-map", "1:s:0", "-c:v", "mpeg2video", "-threads:v", "1",
          "-c:s", "copy", "-t", "1"], True),
        ("DV", "mxf_opatom", remux("mxf/Avid-00005.mxf"), True),
    ]


def check(stock, candidate, samples):
    jobs = [(case, pipe) for case in cases(samples) for pipe in (False, True)]
    with ThreadPoolExecutor() as pool:
        rows = list(pool.map(lambda job: compare((stock, candidate), *job), jobs))
    files = sum(rc == 0 for rc, _ in rows)
    print(f"{files} complete descriptor-bearing files/pipes and {len(jobs)-files} refusals matched FFmpeg, "
          f"{sum(size for _, size in rows)} bytes")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("samples", type=Path)
    a = p.parse_args()
    check(a.stock.resolve(), a.candidate.resolve(), a.samples.resolve())
