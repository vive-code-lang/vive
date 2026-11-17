"""Compare every output band of the registered audio crossover against stock FFmpeg."""
import argparse
from dataclasses import dataclass
import math
from pathlib import Path
import struct
import subprocess
import tempfile

from upstream.api_client import build_test_client


@dataclass(frozen=True)
class Case:
    name: str
    splits: str
    bands: int
    order: int
    gains: str = "1.f"
    channels: int = 2
    samples: int = 513
    block: int = 37
    precision: str = "auto"


def audio(width, channels, count):
    fmt = "f" if width == 4 else "d"
    values = [(((-1.)**ch if n in (0,113,277) else 0.) + .47*math.sin((n+ch)/3.3)
               + .23*math.cos((n+2*ch)/11.7)) for n in range(count) for ch in range(channels)]
    return struct.pack(f"<{len(values)}{fmt}",*values)


def outputs(exe, dest, case, width, mux):
    raw,fmt = ("f32le","fltp") if width==4 else ("f64le","dblp")
    stems = "".join(f"[b{i}]" for i in range(case.bands))
    graph = (f"aformat={fmt},asetnsamples=n={case.block}:p=0,asetpts=PTS+91,"
             f"acrossover=split='{case.splits}':order={case.order}:gain='{case.gains}':level=.89:"
             f"precision={case.precision}"+stems)
    flags = [exe,"-hide_banner","-nostats","-nostdin","-v","error","-filter_complex_threads","2","-copyts",
             "-f",raw,"-ar","16000","-ac",str(case.channels),"-i","pipe:0","-filter_complex",graph]
    paths = [dest/f"band-{i}" for i in range(case.bands)]
    for i,path in enumerate(paths):
        flags.extend(("-map", f"[b{i}]",
                      "-enc_time_base:a","filter","-c:a","pcm_"+raw,"-f",mux,"-y",path))
    run = subprocess.run(flags,input=audio(width,case.channels,case.samples),capture_output=True)
    data = [p.read_bytes() if p.exists() else b"" for p in paths]
    for p in paths:p.unlink(missing_ok=True)
    return run,data


def check(stock,selected):
    cases = [Case(f"order-{order}", "635|1950",3,order,".77|-3dB|1.11",precision="auto")
             for order in range(10)]
    cases.extend((
        Case("unsplit","",1,0,"-.89"),
        Case("unordered NaN split","407|nan|1731",4,2,".7|-.5|.9|.8",samples=113,block=17),
        Case("infinite frequency","+inf",2,1,"1|.7",samples=59,block=13),
        Case("largest binary32 frequency","3.4028234663852886e38",2,9,".81|-.3",samples=145,block=37),
        Case("nonfinite gains","151|1721",3,2,"nan|+inf|-inf",samples=67,block=11),
        Case("one-sample frames","617",2,1,"1 .62",channels=1,samples=99,block=1),
        Case("several bands"," 50 | 131  | 440|1073 |3661 ",6,4,"-9dB .5 -0.2",channels=3,block=13),
        Case("float only","130|433",3,2,"1|-3dB",channels=1,precision="float"),
        Case("double only","150.5 | 1e3",3,3,".3 .9 1.2",channels=1,precision="double"),
        Case("maximum splits","|".join(str(137*i) for i in range(1,17))+"|bad",17,9,
             "|".join([".7"]*17)+ "|nonsense",channels=2,samples=65,block=17),
    ))
    streams=samples=records=0
    with tempfile.TemporaryDirectory() as tmp:
        dest=Path(tmp)
        for width in (4,8):
            raw="f32le" if width==4 else "f64le"
            for case in cases:
                for mux in (raw,"framecrc"):
                    (a,first),(b,second) = (outputs(exe,dest,case,width,mux) for exe in (stock,selected))
                    if a.returncode or b.returncode:
                        raise ValueError(f"{case.name} exited {a.returncode}/{b.returncode}: {a.stderr[-250:]!r}, {b.stderr[-250:]!r}")
                    for i,(left,right) in enumerate(zip(first,second)):
                        if left!=right:
                            off=next((k for k,(x,y) in enumerate(zip(left,right)) if x!=y),min(len(left),len(right)))
                            raise ValueError(f"{case.name} band {i} {mux} differs at byte {off} ({len(left)}/{len(right)})")
                        if mux==raw:samples+=len(left)//width
                        else:records+=sum(line.startswith(b"0,") for line in left.splitlines())
                        streams+=1
        for case,fragment in (
            (Case("bad freq","xxx",2,0),b"Invalid syntax for frequency[0]"),
            (Case("zero split","300|0",3,1),b"must be positive"),
            (Case("unordered","300|211",3,0),b"must be in increasing order"),
            (Case("bad gain","250",2,0,"1|wat"),b"Invalid syntax for gain[1]"),
        ):
            rows=[outputs(exe,dest,case,4,"f32le")[0] for exe in (stock,selected)]
            if not rows[0].returncode or rows[0].returncode!=rows[1].returncode or any(fragment not in p.stderr for p in rows):
                raise ValueError(f"{case.name}: {[(p.returncode,p.stderr[-180:]) for p in rows]}")
    print(f"acrossover: {streams} matching band PCM/framecrc streams, {samples} samples, "
          f"{records} timing records, four matched refusal diagnostics")


def native(stock, selected):
    with tempfile.TemporaryDirectory() as temp:
        public = []
        for ffmpeg in (stock, selected):
            client = build_test_client(ffmpeg.resolve().parent, Path(__file__).with_name("live.c"),
                                       Path(temp) / "bands")
            public.append(subprocess.check_output([client]))
    a, b = public
    pos = records = 0
    while pos < len(a):
        mode, order, width, frame, band, samples = struct.unpack_from("=6I", a, pos)
        end = pos + 24 + 2 * width * samples
        if a[pos:end] != b[pos:end]:
            first = next((k for k, (x, y) in enumerate(zip(a[pos:end], b[pos:end])) if x != y), None)
            raise ValueError(f"crossover round {mode}, order {order}, width {width}, frame {frame}, "
                             f"band {band} at record byte {first}")
        pos = end
        records += 1
    if records != 720 or len(a) != len(b):
        raise ValueError(f"incomplete crossover graphs: {records} records, {len(a)}/{len(b)} bytes")
    print(f"acrossover: {records} matching held stereo band frames and four downstream cancellations")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("selected",type=Path)
    parser.add_argument("--native",action="store_true")
    args=parser.parse_args()
    check(args.stock,args.selected)
    if args.native:native(args.stock,args.selected)
