"""Compare registered PCM rechunk filters, packet references and fault recovery."""
import argparse
import gzip
import errno
import json
import resource
from collections import Counter
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link

NOPTS = -(1 << 63)
EOF = -int.from_bytes(b"EOF ", "little")
WRAPPED = ("av_packet_alloc", "av_new_packet", "av_packet_copy_props", "av_packet_ref")


def build_client(product, exe, instrument):
    args = client_link(product)
    args[args.index("ffprobe_g")] = str(exe)
    san = ["-fsanitize=address,undefined", "-fno-omit-frame-pointer",
           "-fno-sanitize-recover=all"] if instrument else []
    subprocess.run([args[0], *san, "-I.", "-Isrc", HERE / "client.c",
                    *["-Wl,--wrap=" + symbol for symbol in WRAPPED], *args[1:]],
                   cwd=product, check=True)


def send(id, size, pts=0, dts=0):
    return f"S:{id}:{size}:{pts}:{dts}"


def setup(codec="pcm_s16le", channels=2, rate=48000, tb=48000, chunk=4,
          pad=1, frame="0", aliases=0, shell_fault=0):
    return [codec, channels, rate, tb, chunk, pad, frame, aliases, shell_fault]


def cases(codecs):
    for name, bits in codecs.items():
        for pad in (0, 1):
            channels = 1 if pad else 2
            width = bits * channels // 8
            target = 4 * width
            yield ("tail", name, pad, width), [*setup(name, channels, pad=pad, aliases=pad),
                    "R", send(1, target - 1, NOPTS, -13), "R", "L", "E", "H", "R", "X", "T", "L", "U", "L"]
        width = bits * 2 // 8
        target = 4 * width
        yield ("split", name), [*setup(name),
            "R", send(1, 3 * target + 1, -17, NOPTS), send(2, 1), "H",
            send(3, target-1, 113, 112), "R", "H", "R", "L", "R", "E", "R", "X", "T", "L", "U", "L"]
        yield ("move", name), [*setup(name), send(1, target, -4, -5), "H",
                               "E", "R", send(2, 1), "X", "T", "U"]
    yield ("fraction",), [*setup("pcm_u8", 1, 10, 10, frame="3"),
                           send(1, 12, -37, -39), "H", "R", "H", "R", "E", "H", "R", "X", "T", "U"]
    yield ("ntsc",), [*setup("pcm_s16le", 1, frame="30000/1001", aliases=1),
        send(1, 2*5000, -4500, 27), "H", "R", "R", "R", "E", "H", "R", "X", "T", "U"]
    yield ("flush",), [*setup("pcm_u8", 1, 10, 10, frame="3"), send(1, 1), "R", "L",
                       "F", "L", send(2, 9, 10, -2), "H", "F", "L", "R",
                       send(3, 3, 20, 18), "H", "E", "R", "X", "T", "U", "L"]
    yield ("rescale",), [*setup(rate=48000, tb=90000), send(1, 48, -90000, NOPTS),
                         "H", "H", "H", "E", "R", "X", "T", "U"]
    yield ("empty",), [*setup(), "R", send(1, 0), "R", "L", "E", "R", "R", "F",
                       "R", send(2, 16), "R", "E", "R", "X"]
    for kind in ("a", "p", "m", "r"):
        yield ("fault", kind), [*setup(), send(1, 40 if kind == "r" else 7, -9, -11),
            "!" + kind, "R", "L", "H", "R", "E", "H", "R", "X", "T", "L", "U", "L"]
    # Shell 1 and shell 2 can independently fail after the BSF framework is allocated.
    for nth in (1, 2):
        yield ("init_nomem", nth), setup(shell_fault=nth)
    for label, params in (("channels", dict(channels=0)), ("rate", dict(rate=0)),
                          ("fine", dict(rate=1, frame="2")), ("large", dict(chunk=2147483647)),
                          ("unsupported", dict(codec="aac")), ("opts", dict(chunk=0, pad=3, frame=-1))):
        yield ("invalid", label), [*setup(**params), "R", "E", "R", "X"]


def execute(exe, args):
    result = subprocess.run([exe, *map(str, args)], capture_output=True, timeout=15)
    if result.returncode or result.stderr:
        raise RuntimeError((exe, args, result.returncode, result.stderr.decode(errors="replace")))
    return result.stdout


def data(id, size):
    return bytes((29*id + 13*j) % 256 for j in range(size))


def inspect(label, trace):
    rows = [r.split("\t") for r in trace.decode().splitlines()]
    by = lambda event: [r for r in rows if r[0] == event]
    packets = by("P")
    out = [bytes.fromhex(r[15]) for r in packets]
    sizes = [len(b) for b in out]
    receive = [int(r[1]) for r in by("R")]
    for r in packets + by("T"):
        owner = int(r[11])
        assert owner == int(r[12]) and int(r[13]) == 1
        assert bytes.fromhex(r[14].split("=")[1]) == bytes((ord("i"), 0, ord("A")+owner, 0))
    assert all(r[2:] == ["1", "1"] for r in by("D"))
    kind = label[0]
    if kind == "tail":
        _, codec, pad, width = label
        length = 4*width - 1
        silence = {"pcm_alaw": 0xd5, "pcm_mulaw": 0xff, "pcm_vidc": 0xff, "pcm_u8": 0x80}.get(codec, 0)
        assert out == [data(1, length) + bytes([silence])*pad]
        assert packets[0][1:4] == [str(NOPTS), "-13", str(4 if pad else length//width)]
        assert packets[0][8:11] == ["0", "0", "1"]
        assert receive == [-errno.EAGAIN, -errno.EAGAIN, 0, EOF]
        assert by("L") == [["L","1","1","0"], ["L","1","1","0"], ["L","1","1","1"]]
    elif kind == "split":
        size = sizes[0]
        assert sizes == [size]*4
        assert b"".join(out) == data(1, 3*size+1) + data(3, size-1)
        assert [int(r[8]) for r in packets] == [1,1,1,0]
        assert [int(r[9]) for r in packets] == [0,size,2*size,0]
        assert [int(r[1]) for r in packets] == [-17,-13,-9,-5]
        assert all(int(r[2]) == NOPTS for r in packets)
        assert by("S")[1][2:] == [str(-errno.EAGAIN), "1"]
    elif kind == "move":
        assert len(packets) == 1 and out == [data(1, sizes[0])] and packets[0][8:11] == ["1","0","1"]
        assert by("S")[-1][2:] == [str(-errno.EINVAL), "1"]
    elif kind in ("fraction", "ntsc"):
        durations = [3,4,3,3] if kind == "fraction" else [1602,1601,1602,1601]
        assert [int(r[3]) for r in packets] == durations
    elif kind == "flush":
        assert sizes == [3,3] and [r[11] for r in packets] == ["2","3"]
        assert by("L")[0:2] == [["L","1","1","0"], ["L","1","1","1"]]
    elif kind == "rescale":
        assert [int(r[1]) for r in packets] == [-48000,-47996,-47992]
        assert all(int(r[2]) == NOPTS for r in packets)
    elif kind == "empty":
        assert len(packets) == 1 and sizes == [16] and 0 in receive
    elif kind == "fault":
        assert receive[0] == -errno.ENOMEM and by("R")[0][2] == "1" and packets
        size = 40 if label[1] == "r" else 7
        assert b"".join(out).startswith(data(1, size))
        assert by("L")[0] == ["L","1","0","0"]
        if label[1] == "m":
            assert by("M") == [["M", str(-errno.ENOMEM), "0", "0", "1"]]
    elif kind == "init_nomem":
        assert by("I")[0][1::2] == [str(-errno.ENOMEM), "1"]
    elif kind == "invalid":
        if label[1] == "opts":
            assert all(int(x) < 0 for x in by("O")[0][1:])
        else:
            assert by("I")[0][1] == str(-errno.EINVAL)
    return Counter(contexts=1, receive=len(receive), send=len(by("S")), packets=len(packets),
                   bytes=sum(sizes), held_reads=len(by("T")),
                   held_bytes=sum(len(bytes.fromhex(r[15])) for r in by("T")),
                   owners=len(by("D")), injected_failures=int(kind in ("fault", "init_nomem")))


def signed_boundaries(products, exes):
    # Stock C has signed overflow on these calls. Record its actual process
    # result separately rather than equating it with a valid parity outcome.
    def no_core():
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    observations = []
    probes = {
        "sample_width": setup(channels=1 << 28),
        "split_pts": [*setup(), send(1, 48, (1 << 63)-2, -4), "H", "H", "H",
                      "E", "R", "X", "T", "U"],
    }
    for label, args in probes.items():
        for (name, _), exe in zip(products, exes):
            res = subprocess.run([exe, *map(str, args)], capture_output=True,
                                 text=True, timeout=15, preexec_fn=no_core)
            observations.append(dict(probe=label, arm=name, returncode=res.returncode,
                                     arguments=args, stdout=res.stdout, stderr=res.stderr))
            if name == "vive":
                assert res.returncode == 0 and not res.stderr, res
                if label == "sample_width":
                    assert f"I\t{-errno.EINVAL}\t1/48000\t0" in res.stdout
                else:
                    pts = [int(row.split("\t")[1]) for row in res.stdout.splitlines()
                           if row.startswith("P\t")]
                    assert pts == [(1 << 63)-2, NOPTS+2, NOPTS+6]
    return observations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--arithmetic", action="store_true",
                        help="record the stock and checked processes on signed arithmetic boundaries")
    options = parser.parse_args()
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    products = [("stock", options.stock)] + ([("vive", options.vive)] if options.vive else [])
    exes = []
    for name, path in products:
        exe = work / ("client-" + name)
        build_client(path.resolve(), exe, options.sanitize)
        exes.append(exe)
    lists = [execute(exe, ["list"]) for exe in exes]
    assert len(set(lists)) == 1
    codecs = {r[0]: int(r[1]) for line in lists[0].decode().splitlines() if (r := line.split("\t"))}
    counts = Counter()
    with gzip.open(work / "traces.jsonl.gz", "wt") as raw:
        for label, args in cases(codecs):
            results = [execute(exe, args) for exe in exes]
            assert len(set(results)) == 1, (label, *[r.decode() for r in results])
            try:
                counts.update(inspect(label, results[0]))
            except (AssertionError, IndexError):
                print(label, results[0].decode(), file=sys.stderr)
                raise
            print(json.dumps(dict(case=label, args=args, trace=results[0].decode())), file=raw)
    if options.arithmetic:
        observations = signed_boundaries(products, exes)
        (work / "arithmetic.json").write_text(json.dumps(observations, indent=2) + "\n")
    summary = dict(arms=[p[0] for p in products], registered_codecs=codecs, **counts)
    (work / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
