"""Compare FFmpeg's waveform monitor across projection, envelope and graticule modes."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from avfilter.video_cases import main

MODES = ("lowpass", "flat", "aflat", "chroma", "color", "acolor", "xflat", "yflat")


def cases():
    for mode in MODES:
        for i,fmt in enumerate(("yuv420p", "yuv422p9le", "yuv444p10le", "yuv420p12le", "gbrp", "yuva444p")):
            for col in (0,1):
                opts = f"filter={mode}:mode={col}:r={i%2}:display={i%3}:components=7:envelope={i%4}"
                yield (fmt, "waveform="+opts, "framecrc", True)
    for i,mode in enumerate(MODES):
        for j,fmt in enumerate(("yuv444p", "yuv444p10le", "gbrp")):
            opts = (f"filter={mode}:components=7:scale={(i+j)%3}:display={(i+2*j)%3}:e=3:mode={i%2}"
                    f":graticule={1+j}:flags=3:opacity=0.61:intensity=0.17:fitmode=size")
            yield fmt,f"vflip,format={fmt},waveform="+opts,"rawvideo",True
    for fmt in ("gray", "gray10le", "yuva444p10le", "yuv411p", "yuv440p", "gbrap"):
        for col in (0,1):
            opts = f"m={col}:c=15:d=1:e=3:tint0=-0.35:tint1=0.82:opacity=1:bgopacity=0.47"
            yield (fmt, "waveform="+opts, "rawvideo", True)
    yield ("yuv420p", "sendcmd=c='0.04 waveform@w intensity 0.9',waveform@w=c=7:d=2", "framecrc",True)
    for i, mode in enumerate(MODES):
        for axis in (0,1):
            prefix = "scale=83:63,format=yuv420p,"
            opts = f"filter={mode}:mode={axis}:components=7:d={i%3}:e=3"
            yield "yuv420p",prefix+"waveform="+opts,"framecrc",True
    # Stock chooses the depth before the passthrough has inherited it.
    # Pin the source format in the oracle so both graphs produce 10-bit pixels.
    graph = ("vflip,format=yuv444p10le,waveform", "vflip,waveform")
    yield ("yuv444p10le", graph, "rawvideo", True)
    for opts in ("filter=unknown", "intensity=1.5", "m=2", "components=8"):
        yield ("yuv420p", "waveform="+opts, "framecrc", False)


if __name__ == "__main__":
    main(cases, __doc__)
