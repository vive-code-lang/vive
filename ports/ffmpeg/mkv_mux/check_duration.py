"""Compare the checked Matroska duration hint with the pinned FFmpeg parser."""
import argparse
import ctypes as C
import itertools
import json
from pathlib import Path
import random
import subprocess

HERE = Path(__file__).resolve().parent
U64 = C.c_uint64


def corpus():
    rng = random.Random(20261026)
    samples = {b"", b" ", b"1.0005", b"-1s", b"01:02:03.99", b"1" + b"0"*4096, b"0." + b"9"*4096 + b"ms"}
    fields = ["0","1","01","059","59","60","9999","10000"]
    for values in itertools.product(fields,repeat=3):
        samples.add(":".join(values).encode())
        samples.add(":".join(values[:2]).encode())
    for sign, base, frac, suffix in itertools.product(
            ("", "+", "-", "--", "-+", " -", "\t+", "-\t-"),
            ("0", "1", "59", "01:02", "01:02:03"),
            ("", ".", ".0", ".000001", ".123456789", ".9999999"),
            ("", "s", "ms", "us", "MS", "x", " ")):
        samples.add((sign+base+frac+suffix).encode())
    for suffix, scale in (("us",1),("ms",1000),("s",1000000)):
        for limit in ((2**63-1)//scale,2**63//scale,2**63-1,2**63):
            for delta, sign, frac in itertools.product(range(-2,3),("","-","--"," -"),("",".999999")):
                samples.add(f"{sign}{limit+delta}{frac}{suffix}".encode())
    for _ in range(2000):
        source = ("%d:%02d:%02d.%09d" % (rng.randrange(10010),rng.randrange(63),
                                           rng.randrange(63),rng.randrange(10**9))).encode()
        samples.add(source)
        i = rng.randrange(len(source))
        samples.add(source[:i]+bytes([rng.randrange(1,256)])+source[i+1:])
    return sorted(samples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("native","runtime","stock-build","work"):
        parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--cc",default="clang")
    opts = parser.parse_args()
    work = opts.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    stock = opts.stock_build.resolve()
    journal = []
    def run(argv,output=None):
        argv = list(map(str,argv))
        proc = subprocess.run(argv,capture_output=True)
        journal.append({"argv":argv,"status":proc.returncode})
        if proc.returncode:
            raise RuntimeError(proc.stderr.decode()+proc.stdout.decode())
        if output:
            output.write_bytes(proc.stdout)
    units = []
    for stem, name in (("duration","mkv_tag_microseconds"),("policy","mkv_duration_hint")):
        unit = work/(name+".c")
        run([opts.native,"export",HERE/(stem+".vive"),name,"vive_"+name],unit)
        units.append(unit)
    so = work/"checked.so"
    run([opts.cc,"-std=c11","-O2","-shared","-fPIC","-I",opts.runtime,*units,"-o",so])
    shim = work/"oracle.c"
    shim.write_text('#include "libavutil/parseutils.h"\n'
                    'int duration_oracle(const char *s,int64_t *us){return av_parse_time(us,s,1);}\n')
    run([opts.cc,"-shared","-fPIC","-I",stock,"-I",stock/"src",shim,stock/"libavutil/libavutil.a",
         "-pthread","-lm","-o",work/"oracle.so"])
    oracle = C.CDLL(str(work/"oracle.so")).duration_oracle
    oracle.argtypes = [C.c_char_p,C.POINTER(C.c_int64)]
    checked = C.CDLL(str(so))
    parse, hint = checked.vive_mkv_tag_microseconds, checked.vive_mkv_duration_hint
    parse.argtypes = [C.c_char_p,C.c_size_t,C.POINTER(U64)]
    hint.argtypes = [C.c_char_p,C.c_size_t]*3+[C.POINTER(U64)]*2
    parse.restype = hint.restype = C.c_bool
    samples = corpus()
    values, observations = {}, []
    for text in samples:
        prior, out = C.c_int64(), U64(0x5555555555555555)
        status = oracle(text,C.byref(prior))
        expected = prior.value if status >= 0 and prior.value > 0 else 0
        assert parse(text,len(text),C.byref(out)) and out.value == expected, (text,status,prior.value,out.value)
        values[text] = expected
        observations.append([text.hex(),status,prior.value,out.value])
    rng = random.Random(612)
    triples = list(itertools.product((b"",b"1.0005",b"-1s",b"01:02:03.99"),repeat=3))
    triples += [tuple(rng.choices(samples,k=3)) for _ in range(512)]
    groups = []
    for group in triples:
        expected = values[group[0]] or max(values[x] for x in group[1:])
        known, ticks = U64(9), U64(9)
        inputs = [v for x in group for v in (x,len(x))]
        assert hint(*inputs,C.byref(known),C.byref(ticks))
        assert (known.value,ticks.value) == (int(expected>0),(expected+500)//1000), group
        groups.append([[s.hex() for s in group],known.value,ticks.value])
    result = {"inputs":len(samples),"positive":sum(v>0 for v in values.values()),
              "triples":len(groups),"stock_build":str(stock),"compiler":opts.cc}
    for name, data in (("inputs",observations),("triples",groups),("commands",journal),("results",result)):
        (work/(name+".json")).write_text(json.dumps(data)+"\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
