"""Compare the four original Ogg mux header builders, comment envelope and registered pages."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def probe(build, source, out, objects, includes):
    stock = (build / "src").resolve()
    link = client_link(build)
    at = link.index("ffprobe_g")
    link[at:at + 1] = [out, "-std=c17", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", source,
                        "-I", stock, "-I", build.parent / "link", "-I", stock / "libavformat", "-I", stock / "compat/stdbit",
                        *(x for path in includes for x in ("-I", path)), HERE / "headers_probe.c", *objects]
    subprocess.run(link, cwd=build, check=True)
    return subprocess.check_output([out]).splitlines()


def main(args):
    stock, candidate, out = args.stock.resolve(), args.candidate.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    old = probe(stock, (stock / "src").resolve(), out / "stock-headers", [], [])
    new = probe(candidate, args.source.resolve() if args.source else (candidate / "src").resolve(),
                out / "surface-headers", [p.resolve() for p in args.object], [p.resolve() for p in args.include])
    assert len(old) == len(new)
    for n, (a, b) in enumerate(zip(old, new)):
        assert a == b, (n, a[:1000], b[:1000])
    for name in ("ogg", "oga", "ogv", "spx", "opus"):
        options = [subprocess.check_output([build / "ffmpeg", "-hide_banner", "-h", "muxer=" + name],
                                           stderr=subprocess.STDOUT) for build in (stock, candidate)]
        assert options[0] == options[1] and ("Muxer " + name + " ").encode() in options[0], name
    builders = [x for x in old if x.startswith(b"builder")]
    pages = [x for x in old if x.startswith(b"mux")]
    envelopes = [x for x in old if x.startswith(b"envelope")]
    assert len(pages) == 4 and all(b"4f676753" in x for x in pages)
    assert any(b"4f70757354616773" in x and b"43484150544552303030" in x for x in builders)
    assert any(b": -12 " in x for x in builders) and envelopes[-1].endswith(b" : -1 -")
    print(f"{len(builders)} coupled headers, {len(envelopes)} envelopes, and {len(pages)} registered muxes matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--source", type=Path, help="overlay containing the candidate libavformat/oggenc.c")
    p.add_argument("--include", type=Path, action="append", default=[])
    p.add_argument("--object", type=Path, action="append", default=[])
    p.add_argument("--out", type=Path, required=True)
    main(p.parse_args())
