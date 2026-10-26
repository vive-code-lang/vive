"""Compare authored Netpbm pixels with stock FFmpeg and optional checked exports."""
import argparse
from contextlib import nullcontext
import ctypes as ct
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import struct
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
sys.path.insert(0, str(PORT))
from reference import RELEASE, REVISION, ROOT
from pnm.fixtures import make, normalized, pictures, refusals

SENTINEL = 0xf00d6e7abac00001
GUARD = 16
U64 = ct.c_uint64
VIEW = (ct.c_void_p, ct.c_size_t)


def require(label, actual, expected):
    if actual == expected:
        return
    if isinstance(actual, bytes) and isinstance(expected, bytes):
        i = next((i for i, (a,b) in enumerate(zip(actual,expected)) if a != b), min(len(actual),len(expected)))
        raise AssertionError(f"{label}: first differing byte {i}, lengths {len(actual)}/{len(expected)}; "
                             f"got {actual[i:i+8].hex()}, expected {expected[i:i+8].hex()}")
    raise AssertionError(f"{label}: got {actual!r}, expected {expected!r}")


def run(argv, data=None):
    return subprocess.run(list(map(str,argv)), input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20)


def error_text(p, work):
    lines = p.stderr.decode(errors="replace").splitlines()
    return re.sub(r" @ 0x[0-9a-fA-F]+", "", lines[0].replace(str(work), "$WORK")) if lines else ""


class Stock:
    def __init__(self, exe, work):
        self.exe, self.work = exe, work
        self.version = run([exe,"-version"]).stdout.decode().splitlines()[:3]
        assert f"ffmpeg version {RELEASE} " in self.version[0], self.version

    def decode(self, name, family, fmt, wire, transport, count=1):
        path = self.work / f"{name}.{family}"
        path.write_bytes(wire)
        pipe = transport == "pipe"
        args = [self.exe, "-v", "error", "-xerror", "-f", "image2pipe" if pipe else "image2",
                "-threads:v", "1", "-c:v", family, "-i", "pipe:0" if pipe else path,
                "-frames:v", str(count), "-c:v", "rawvideo", "-threads:v", "1", "-pix_fmt", fmt,
                "-f", "rawvideo", "pipe:1"]
        return run(args, wire if pipe else None)

    def encode(self, p, transport):
        pipe = transport == "pipe"
        raw = self.work / f"{p.name}.raw"
        raw.write_bytes(p.pixels)
        dest = self.work / f"{p.name}-encoded.{p.family}"
        args = [self.exe,"-v","error","-y","-f","rawvideo","-pixel_format",p.fmt,
                "-video_size",f"{p.width}x{p.height}","-i","pipe:0" if pipe else raw,
                "-frames:v","1","-threads:v","1","-c:v",p.family,"-f","image2pipe" if pipe else "image2",
                "pipe:1" if pipe else dest]
        r = run(args,p.pixels if pipe else None)
        require(p.name+" stock encoder status "+error_text(r,self.work),r.returncode,0)
        return r.stdout if pipe else dest.read_bytes()


def check_stock(stock, pic):
    expected, results = pic.pixels, {}
    for route in ("file","pipe"):
        p = stock.decode(pic.name,pic.family,pic.fmt,pic.wire,route)
        if not pic.stock_difference:
            require(pic.name+" "+route+" stock status "+error_text(p,stock.work),p.returncode,0)
            require(pic.name+" "+route+" decoded pixels",p.stdout,expected)
        elif pic.stock_alternate is not None:
            require(pic.name+" stock-specific first frame "+route,p.stdout,pic.stock_alternate)
        else:
            assert p.returncode or p.stdout != expected, (pic.name,route)
        require(pic.name+" "+route+" stock binary encoding",stock.encode(pic,route),pic.binary_encoding)
        results[route] = dict(status=p.returncode, produced=len(p.stdout), matches_authored=p.stdout==expected,
                              stock_binary_encoder_exact=True)
        if pic.stock_difference:
            results[route].update(stock_hex=p.stdout.hex(), authored_hex=expected.hex(),
                                  first_message=error_text(p,stock.work))
    return dict(kind=pic.kind, raster=[pic.width,pic.height], maxval=pic.maximum, native_format=pic.fmt,
                raw_bytes=len(expected), difference=pic.stock_difference, routes=results)


def bad_stock(stock, v):
    result = {}
    for tr in ("file","pipe"):
        p = stock.decode(v.name,v.family,v.fmt,v.wire,tr)
        result[tr] = dict(status=p.returncode, raw_hex=p.stdout.hex(), first_message=error_text(p,stock.work))
    return result


class Native:
    def __init__(self, library, journal=None):
        self.journal = journal
        lib = ct.CDLL(str(library.resolve()))
        self.info_fn, self.decode_fn, self.encode_fn = lib.vive_pnm_info, lib.vive_pnm_decode, lib.vive_pnm_encode
        for fn, args in ((self.info_fn, [*VIEW,*([ct.POINTER(U64)]*6)]),
                         (self.decode_fn, [*VIEW,*VIEW,ct.POINTER(U64)]),
                         (self.encode_fn, [*VIEW,*VIEW,U64,U64,U64,U64,ct.POINTER(U64)])):
            fn.argtypes, fn.restype = args, ct.c_bool

    def record(self, op, ok, data, capacity, args, expected):
        if self.journal is not None:
            self.journal.write(struct.pack("<BB7Q", op, ok, len(data), capacity, *args, len(expected)))
            self.journal.write(data)
            self.journal.write(expected)

    def info(self, wire):
        words = [U64(SENTINEL+i) for i in range(6)]
        ok = self.info_fn(wire,len(wire),*[ct.byref(x) for x in words])
        values = [x.value for x in words]
        if not ok:
            require("info failure keeps all six result words",values,[SENTINEL+i for i in range(6)])
        self.record(0,ok,wire,0,(0,0,0,0),struct.pack("<6Q",*values) if ok else b"")
        return values if ok else None

    def transform(self, fn, data, capacity, args=(), valid=True):
        buf = (ct.c_ubyte * (capacity+2*GUARD))(*([0xa5] * (capacity+2*GUARD)))
        written = U64(SENTINEL)
        ok = fn(data,len(data),ct.byref(buf,GUARD),capacity,*args,ct.byref(written))
        require("native transform result",ok,valid)
        require("left guard",bytes(buf[:GUARD]),b"\xa5"*GUARD)
        require("right guard",bytes(buf[GUARD+capacity:]),b"\xa5"*GUARD)
        output = bytes(buf[GUARD:GUARD+written.value]) if ok else b""
        self.record(1 if fn is self.decode_fn else 2,ok,data,capacity,args or (0,0,0,0),output)
        if not ok:
            require("refused result word",written.value,SENTINEL)
            return b""
        assert written.value <= capacity
        require("untouched suffix of destination",bytes(buf[GUARD+written.value:GUARD+capacity]),
                b"\xa5"*(capacity-written.value))
        return output


def check_native(codec, cases, invalid, stock):
    counts = dict(images=0, source_samples=0, short_decode=0, short_encode=0, refusals=0,
                  bad_encode=0, every_raw_prefix=0, cross_decodes=0)
    for pic in cases:
        try:
            expected = pic.pixels
            require("header kind, extent, maxval, raster and bytes",codec.info(pic.wire),
                    [pic.kind,pic.width,pic.height,pic.maximum,len(pic.header),len(expected)])
            raw = codec.transform(codec.decode_fn,pic.wire,len(expected)+3)
            require("decoded samples",raw,expected)
            codec.transform(codec.decode_fn,pic.wire,len(expected)-1,valid=False)
            counts["short_decode"] += 1
            args = (4+(pic.kind-1)%3,pic.width,pic.height,pic.bits)
            output = codec.transform(codec.encode_fn,raw,len(pic.binary_encoding)+3,args)
            require("canonical binary encoding",output,pic.binary_encoding)
            codec.transform(codec.encode_fn,raw,len(output)-1,args,valid=False)
            codec.transform(codec.encode_fn,raw[:-1],len(output),args,valid=False)
            counts["short_encode"] += 2
            if pic.name in ("p1-spaced","p2-raster-comment-digits","p3-header-six-spaces",
                            "p4-tail-9","p5-max-65534","p6-max-258"):
                p = stock.decode(pic.name+"-vive-output",pic.family,pic.fmt,output,"pipe")
                require("stock decoder accepts emitted bytes",p.returncode,0)
                require("stock decoder reproduces checked pixels",p.stdout,raw)
                counts["cross_decodes"] += 1
            counts["images"] += 1
            counts["source_samples"] += len(pic.samples)
        except Exception as e:
            raise AssertionError(f"{pic.name}: {e}") from e
    for v in invalid:
        try:
            info = codec.info(v.wire)
            if v.header_ok is not None:
                require("malformed/header-only boundary",info is not None,v.header_ok)
            codec.transform(codec.decode_fn,v.wire,64,valid=False)
            counts["refusals"] += 1
        except Exception as e:
            raise AssertionError(f"{v.name}: {e}") from e
    for pic in cases:
        if pic.name in ("p4-tail-9","p5-every-raster-delimiter","p6-space-hash-nul"):
            for end in range(len(pic.wire)):
                codec.transform(codec.decode_fn,pic.wire[:end],len(pic.pixels),valid=False)
                counts["every_raw_prefix"] += 1
    for args in ((1,1,1,1),(2,1,1,8),(3,1,1,8),(7,1,1,8),(4,1,1,8),(5,1,1,1),(6,1,1,15),
                 (4,0,1,1),(5,1,0,8),(6,1<<32,1<<32,16)):
        codec.transform(codec.encode_fn,b"\0"*6,64,args,valid=False)
        counts["bad_encode"] += 1
    return counts


def stock_sequences(stock, cases):
    result = {}
    for k in range(1,7):
        options = [p for p in cases if p.kind==k and not p.stock_difference]
        a = options[0]
        b = next((p for p in options[1:] if (p.width,p.height,p.fmt)==(a.width,a.height,a.fmt)),a)
        p = stock.decode(f"sequence-p{k}",a.family,a.fmt,a.wire+b.wire,"pipe",2)
        require("two-image stock pipe status",p.returncode,0)
        require("two-image stock pipe pixels",p.stdout,a.pixels+b.pixels)
        result[f"P{k}"] = dict(frames=2,bytes=len(p.stdout))
    return result


def sweep_8bit(stock, codec):
    reports = {}
    for kind in (2, 3, 5, 6):
        images, raw = [], []
        for maximum in range(1, 256):
            values = [x % (maximum+1) for x in range(256)]
            if kind in (3, 6):
                values = [n for v in values for n in (v, maximum-v, (7*v)%(maximum+1))]
            pic = make(f"sweep-p{kind}-{maximum}",kind,256,1,maximum,values)
            expected = pic.pixels
            if codec:
                require(pic.name,codec.transform(codec.decode_fn,pic.wire,len(expected)),expected)
            images.append(pic.wire)
            raw.append(expected)
        r = stock.decode(f"sweep-p{kind}",pic.family,pic.fmt,b"".join(images),"pipe",len(images))
        require(f"P{kind} all-MAXVAL stock pipe status "+error_text(r,stock.work),r.returncode,0)
        require(f"P{kind} all-MAXVAL stock pixels",r.stdout,b"".join(raw))
        reports[f"P{kind}"] = dict(frames=len(images), distinct_legal_maxval_sample_pairs=sum(range(2,257)),
                                   output_bytes=len(r.stdout), checked=bool(codec))
    pairs = [(m,v) for m in range(1,256) for v in range(m+1)]
    reports["distinct_plain_raw_values"] = sum(normalized(v,m,True) != normalized(v,m,False) for m,v in pairs)
    reports["maxima_mapping_white_to_zero_in_binary"] = [m for m in range(1,256) if normalized(m,m,False)==0]
    return reports


def cli_cases(app, stock, cases, invalid, jobs):
    work = stock.work
    def formats(route):
        return "image2pipe" if route == "pipe" else "image2"
    def decode(src, dest, fmt, route, family=None, data=None):
        force = ["-c:v",family] if family else []
        return run([app,"-y","-f",formats(route),*force,"-i",src,"-pix_fmt",fmt,"-f","rawvideo",dest],data)
    def try_image(pic):
        raw, encoded = pic.pixels, pic.binary_encoding
        source = work / (pic.name+"."+pic.family)
        source.write_bytes(pic.wire)
        rawfile = work / (pic.name+"-app.raw")
        rawfile.write_bytes(raw)
        for route in ("file","pipe"):
            pipe = route == "pipe"
            output = work / (pic.name+"-app-decode.raw")
            result = decode("-" if pipe else source,"-" if pipe else output,pic.fmt,route,pic.family,
                            pic.wire if pipe else None)
            require(pic.name+" CLI decode status "+error_text(result,work),result.returncode,0)
            require(pic.name+" CLI decoded pixels",result.stdout if pipe else output.read_bytes(),raw)
            output = work / (pic.name+"-app-encoded."+pic.family)
            result = run([app,"-y","-f","rawvideo","-pix_fmt",pic.fmt,"-video_size",f"{pic.width}x{pic.height}",
                          "-i","-" if pipe else rawfile,"-c:v",pic.family,"-f",formats(route),
                          "-" if pipe else output],raw if pipe else None)
            require(pic.name+" CLI encode status "+error_text(result,work),result.returncode,0)
            require(pic.name+" CLI binary encoding",result.stdout if pipe else output.read_bytes(),encoded)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(try_image,cases))
    # Every family gets sniffed and rejected under an explicitly wrong decoder.
    for kind in range(1,7):
        pic = next(p for p in cases if p.kind==kind)
        variant = "gray8" if pic.fmt=="gray" else pic.fmt
        result = decode("pipe:0","pipe:1",variant,"pipe",data=pic.wire)
        require(pic.name+" CLI sniff status",result.returncode,0)
        require(pic.name+" CLI sniff pixels",result.stdout,pic.pixels)
        wrong = {"pbm":"pgm","pgm":"ppm","ppm":"pbm"}[pic.family]
        result = decode("pipe:0","pipe:1",pic.fmt,"pipe",wrong,pic.wire)
        assert result.returncode != 0 and not result.stdout, pic.name
    for v in invalid:
        source, output = work/(v.name+"-app-input."+v.family), work/(v.name+"-app-output.raw")
        source.write_bytes(v.wire)
        original = b"existing destination\0with old bytes"
        output.write_bytes(original)
        result = decode(source,output,v.fmt,"file",v.family)
        valid_pam = v.name == "p7-outside-profile"
        if valid_pam:
            require(v.name+" supported PAM file status",result.returncode,0)
            require(v.name+" supported PAM file pixels",output.read_bytes(),b"A")
        else:
            assert result.returncode != 0, v.name
            require(v.name+" refusal preserves existing named destination",output.read_bytes(),original)
        result = decode("-","-",v.fmt,"pipe",v.family,v.wire)
        if valid_pam:
            require(v.name+" supported PAM pipe status",result.returncode,0)
            require(v.name+" supported PAM pipe pixels",result.stdout,b"A")
        else:
            assert result.returncode != 0 and not result.stdout, v.name
    refusal_count = sum(v.name != "p7-outside-profile" for v in invalid)
    return dict(images=len(cases),file_decodes=len(cases),pipe_decodes=len(cases),file_encodes=len(cases),
                pipe_encodes=len(cases),sniffed_headers=6,forced_decoder_mismatch=6,
                preserved_destinations=refusal_count,empty_failed_stdout=refusal_count,
                pam_file_and_pipe_decodes=2*(len(invalid)-refusal_count))


def compile_native(compiler, source, work, cc, runtime):
    units = []
    for proc in ("pnm_info","pnm_decode","pnm_encode"):
        unit = work/(proc+".c")
        with unit.open("wb") as stream:
            subprocess.run([compiler,"export",source,proc,"vive_"+proc],stdout=stream,check=True)
        units.append(unit)
    lib=work/"pnm-oracle.so"
    subprocess.run([cc,"-O2","-shared","-fPIC","-std=c11","-I",runtime,*units,"-o",lib],check=True)
    return lib


def sanitized_replay(args, work):
    units = [args.emitted / (proc+".c") for proc in ("pnm_info","pnm_decode","pnm_encode")]
    flags = ["-std=c11", "-O1", "-g", "-fno-omit-frame-pointer", "-fsanitize=address,undefined",
             "-fno-sanitize-recover=all"]
    probe = work/"pnm-sanitized"
    subprocess.run([args.cc,*flags,"-I",args.runtime,HERE/"sanitize.c",*units,"-o",probe],check=True)
    p = run([probe, work/"calls.bin"])
    if p.returncode or p.stderr:
        raise AssertionError(f"sanitizer failure {p.returncode}: {p.stderr.decode(errors='replace')}")
    rows = [list(map(int,line.split())) for line in p.stdout.decode().splitlines()]
    return dict(flags=flags, runtime_revision=args.runtime_revision, exact_malloc_views=True, zero_length_byte_poisoned=True,
                operations={["info","decode","encode"][op]:dict(refusals=no,successes=yes) for op,no,yes in rows},
                returncode=p.returncode, diagnostic_bytes=len(p.stderr))


def compact(report, args):
    images, bad = report["images"], report["refused_by_checked_profile"]
    different = {k:v["difference"] for k,v in images.items() if v["difference"]}
    s = report["all_8bit_maxima"]
    return dict(stock_ffmpeg_revision=REVISION,stock_banner=report["stock_banner"],platform=platform.platform(),
        core_compiler_revision=args.compiler_revision,standalone_base_revision=args.app_base_revision,
        executable_bytes={k:p.stat().st_size for k,p in (("stock",args.stock),("direct_library",args.library),
                          ("standalone_cli",args.app)) if p},
        corpus=dict(authored_images=len(images),native_layouts=["monow","gray","gray16be","rgb24","rgb48be"],
                    stock_transports=["image2 file","image2pipe stdin/stdout"],stock_decode_same_on_both=len(images)-len(different),
                    checked_pictures_match_independent_expected=len(images) if report["checked"] else None,
                    valid_stock_differences=different,stock_encodes_exact_on_both=len(images),
                    stock_two_frame_pipes=report["stock_sequences"],strict_refusals=len(bad), malformed_inputs=len(bad)-1,
                    valid_outside_profile={"p7-outside-profile":"PAM"},
                    stock_produces_pixels_on={t:[k for k,v in bad.items() if v[t]["status"]==0 and v[t]["raw_hex"]]
                                             for t in ("file","pipe")}),
        native=report["checked"],standalone_cli=report["cli"],all_8bit_maxima=s,sanitizers=report["sanitizers"],
        rounding_examples=[dict(maxval=m,sample=v,plain=normalized(v,m,True),binary=normalized(v,m,False))
                           for m,v in [(14,7),(138,138),(254,254),(258,43),(65534,65534)]],
        scope="Single-image checked header, decode, binary encode and CLI. Six two-frame pipe sequences exercise "
              "stock's parser. A native refusal can modify bytes inside the destination view while preserving the result word.")


def check(args, work):
    cases, invalid = pictures(), refusals()
    stock = Stock(args.stock,work)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        goods = dict(zip((p.name for p in cases),pool.map(lambda p:check_stock(stock,p),cases),strict=True))
        bad = dict(zip((p.name for p in invalid),pool.map(lambda p:bad_stock(stock,p),invalid),strict=True))
    result = dict(ffmpeg_revision=REVISION,stock_banner=stock.version,images=goods,refused_by_checked_profile=bad,
                  stock_sequences=stock_sequences(stock,cases),checked=None)
    lib = args.library or (compile_native(args.compiler,args.source,work,args.cc,args.runtime) if args.compiler else None)
    with ((work/"calls.bin").open("wb") if args.sanitize else nullcontext()) as journal:
        codec = Native(lib,journal) if lib else None
        if codec:
            result["checked"] = check_native(codec,cases,invalid,stock)
        result["all_8bit_maxima"] = sweep_8bit(stock,codec)
    if args.sanitize and args.emitted is None:
        args.emitted = work
    result["sanitizers"] = sanitized_replay(args,work) if args.sanitize else None
    result["cli"] = cli_cases(args.app,stock,cases,invalid,args.jobs) if args.app else None
    report = work/"report.json" if args.report is None else args.report
    report.parent.mkdir(parents=True,exist_ok=True)
    report.write_text(json.dumps(result,indent=2)+"\n")
    if args.summary:
        args.summary.parent.mkdir(parents=True,exist_ok=True)
        args.summary.write_text(json.dumps(compact(result,args),indent=2)+"\n")
    print(f"{len(cases)} independently authored pictures, {sum(bool(p.stock_difference) for p in cases)} "
          f"stock distinctions, {len(bad)} strict refusals observed on stock, six pipe sequences; checked={result['checked']}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--stock",type=Path,required=True,help="unmodified FFmpeg 8.1.1 executable")
    ap.add_argument("--work",type=Path,help="retain generated native units, images and report in this directory")
    ap.add_argument("--report",type=Path,help="write portable observations at this path")
    ap.add_argument("--summary",type=Path,help="write a compact rollup of the validated observations")
    ap.add_argument("--jobs",type=int,default=4)
    ap.add_argument("--sanitize",action="store_true",help="replay verified native calls under ASan/UBSan")
    ap.add_argument("--emitted",type=Path,help="emitted PNM C files that produced the supplied --library")
    ap.add_argument("--runtime",type=Path,default=ROOT/"core/runtime",help="runtime headers used for native and sanitizer builds")
    ap.add_argument("--runtime-revision",help="declared source revision of the sanitizer runtime headers")
    ap.add_argument("--compiler-revision",help="declared source revision of the compiler used for these artifacts")
    ap.add_argument("--app-base-revision",help="declared base for the standalone image command under test")
    ap.add_argument("--app",type=Path,help="actual standalone Vive image command")
    ap.add_argument("--source",type=Path,default=HERE/"pnm.vive")
    ap.add_argument("--cc",default="cc")
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--library",type=Path,help="library containing the three checked exports")
    group.add_argument("--compiler",type=Path,help="export three procedures with this nativeC and link them")
    a = ap.parse_args()
    if a.sanitize and not (a.compiler or (a.library and a.emitted)):
        ap.error("--sanitize requires --compiler or both --library and --emitted")
    if a.work:
        a.work.mkdir(parents=True,exist_ok=True)
        check(a,a.work.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            check(a,Path(tmp))
