"""Compare registered MP3 decoders through FFmpeg and the public packet/frame API."""
import argparse
import ctypes as C
from collections import Counter
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[3]))
from ports.ffmpeg.mpaudio.build import HERE, ROOT, OUT, EXPORTS
from ports.ffmpeg.mpaudio.reference import CASES, FATE, MINIMP3, MINIMP3_REV
from ports.ffmpeg.upstream.build import PIN

SAN = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]


def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def link_flags(build):
    entries = {}
    for line in (build / "ffbuild/config.mak").read_text().splitlines():
        if line.startswith("EXTRALIBS-"):
            key, value = line.split("=", 1)
            entries[key] = shlex.split(value)
    return sum((entries["EXTRALIBS-" + lib] for lib in ("avformat", "avcodec", "avutil")), [])


def decoder_object(build, temp, name, mode):
    target = f"libavcodec/mpegaudiodec_{name}.o"
    source = "src/" + target[:-2] + ".c"
    dry = run("make", "-sn", "-W", source, "V=1", target, cwd=build, capture_output=True, text=True)
    command = shlex.split(next(line for line in dry.stdout.splitlines() if line.rstrip().endswith(source)))
    obj = temp / (mode + "-" + Path(target).name)
    for flag, path in [("-MF", obj.with_suffix(".d")), ("-MT", obj), ("-o", obj)]:
        command[command.index(flag) + 1] = str(path)
    flags = SAN if mode == "sanitize" else []
    run(command[0], "-I"+str(temp/"include"), *command[1:], *flags, cwd=build)
    return obj


def observe_admission(root, temp):
    # The production adapter has two explicit native return paths. Trace only
    # these branches in test-only decoder objects. The release still uses its
    # original compiled objects and is compared separately on every AVFrame.
    header = (root/"link/include/vive_mpaudio_adapter.h").read_text()
    branches = [("bits > (unsigned)(s->gb.size_in_bits - pos))", "-1"),
                ("if (pos < 0)", "book")]
    for condition, book in branches:
        branch = condition + "\n        return 0;"
        assert header.count(branch)==1
        header=header.replace(branch, condition+" {\n        mpa_probe_fallback("+book+");\n        return 0;\n    }")
    condition="        return next == (unsigned)pos && !packed ? 0 : AVERROR_EXTERNAL;"
    assert header.count(condition)==1
    header=header.replace(condition, " {\n        if (next == (unsigned)pos && !packed) mpa_probe_fallback(book);\n"+condition+"\n    }")
    directory=temp/"include"
    directory.mkdir(exist_ok=True)
    (directory/"vive_mpaudio_adapter.h").write_text("void mpa_probe_fallback(int);\n"+header)


def clients(root, cc, temp, sanitize):
    result = {}
    observe_admission(root, temp)
    for mode in ["stock", "vive", "probe"] + (["sanitize"] if sanitize else []):
        build = root / ("stock" if mode == "stock" else "vive")
        probe = mode in ("probe", "sanitize")
        flags = SAN if mode == "sanitize" else []
        out = temp / ("api-" + mode)
        libs = [build / f"lib{lib}/lib{lib}.a" for lib in ("avformat", "avcodec", "avutil")]
        extra = link_flags(build)
        obj = []
        if probe:
            extra.remove("-lvive_mpaudio")
            obj.append(HERE / "registered_probe.c")
            for name in EXPORTS:
                dest = temp / (mode + "-" + name + ".o")
                run(cc, "-std=c11", "-O2", *flags, "-I", ROOT / "core/runtime", "-c",
                    f"-Dvive_{name}=real_vive_{name}", root / "link" / (name + ".c"), "-o", dest)
                obj.append(dest)
        if probe:
            obj += [decoder_object(build, temp, name, mode) for name in ("fixed", "float")]
        run(cc, "-std=c11", "-O2", *flags, "-I", build, "-I", (build/"src").resolve(),
            f"-DVIVE_PROBE={int(probe)}", HERE/"registered_api.c", *obj, *libs,
            "-L" + str(root/"link"), *extra, "-o", out)
        result[mode] = out
    return result


def api(exe, codec, fmt, sample, temp, env=None):
    pcm = temp / (exe.name + ".pcm")
    result = subprocess.run([exe, codec, fmt, sample, pcm], capture_output=True,
                            env=os.environ | (env or {}) | {"UBSAN_OPTIONS": "halt_on_error=1"})
    if result.returncode not in (0, 23):
        raise AssertionError((exe.name, sample.name, codec, fmt, result.returncode, result.stderr[-3000:]))
    trace = [line.split() for line in result.stdout.decode().splitlines()]
    assert trace[-1][0] == "E" and trace[-1][-1] == trace[-1][-2], (sample, trace[-1])
    return result.returncode, trace, pcm.read_bytes(), result.stderr.decode(errors="replace")


def cli(root, mode, sample, codec):
    enc = "pcm_s16le" if codec == "mp3" else "pcm_f32le"
    mux = "s16le" if codec == "mp3" else "f32le"
    return run(root/mode/"ffmpeg", "-v", "error", "-c:a", codec, "-f", "mp3", "-i", sample,
               "-c:a", enc, "-f", mux, "-", capture_output=True).stdout


def stats(stderr):
    calls = Counter()
    reorder, alias, sides = Counter(), Counter(), []
    for line in stderr.splitlines():
        words = line.split()
        if words[:1] == ["CALL"]:
            calls[words[1]] += 1
        elif words[:1] == ["REORDER"]:
            reorder[tuple(map(int, words[1:]))] += 1
        elif words[:1] == ["ALIAS"]:
            alias[tuple(map(int, words[1:]))] += 1
        elif words[:1] == ["SIDE"]:
            sides.append(tuple(map(int, words[1:])))
    return calls, reorder, alias, sides


def entropy(stderr):
    books, native, scales = {}, {}, Counter()
    native_scales = 0
    for line in stderr.splitlines():
        w = line.split()
        if w[:1] == ["BOOK"]:
            book, entered, skipped = map(int, w[1:])
            if entered: books[book] = entered
            if skipped: native[book] = skipped
        elif w[:1] == ["NATIVE_SCALE"]:
            native_scales = int(w[1])
        elif w[:1] == ["SCALE"]:
            lsf, block, mixed, scfsi, intensity, consumed = map(int, w[1:])
            scales["lsf" if lsf else "mpeg1"] += 1
            if block==2: scales["mixed" if mixed else "pure_short"] += 1
            if scfsi and block!=2 and not lsf: scales["scfsi_long"] += 1
            if intensity: scales["intensity_right"] += 1
            scales["bits"] += consumed
    return {"book_calls":books,"native_incomplete":native,
            "scalefactors":dict(scales),"native_scalefactors":native_scales}


def corpus(samples):
    return ([samples/(row[0] + ".mp3") for row in CASES] +
            [samples/"mp3-conformance"/(name + ".bit") for name in FATE] +
            [samples/"mpegaudio/extra_overread.mp3"])


def positives(root, executables, samples, temp, inputs=None):
    report = []
    for sample in corpus(samples) if inputs is None else inputs:
        row = {"input": str(sample.relative_to(samples)), "decoders": {}}
        for codec, fmts in (("mp3", ("s16", "s16p")), ("mp3float", ("flt", "fltp"))):
            wire = cli(root, "stock", sample, codec)
            assert cli(root, "vive", sample, codec) == wire, (sample, codec, "CLI")
            layouts = []
            for fmt in fmts:
                stock = api(executables["stock"], codec, fmt, sample, temp)
                assert stock[0] == 0
                native_channels = {x[2] for x in stock[1] if x[0]=="F"}
                if len(native_channels)==1:
                    assert stock[2] == wire, (sample, codec, fmt, "stock vs CLI")
                else:
                    assert sample.name=="l3-he_mode.bit" and native_channels=={"1","2"}
                    assert len(stock[2])>len(wire)
                tested_modes = {}
                for mode in executables:
                    if mode == "stock":
                        continue
                    tested = api(executables[mode], codec, fmt, sample, temp)
                    assert tested[:3] == stock[:3], (sample, codec, fmt, mode, tested[0], tested[3][-1500:])
                    tested_modes[mode] = tested[3]
                calls, reorder, alias, sides = stats(tested_modes["probe"])
                code = entropy(tested_modes["probe"])
                if "sanitize" in tested_modes:
                    assert stats(tested_modes["sanitize"]) == (calls, reorder, alias, sides)
                    assert entropy(tested_modes["sanitize"]) == code
                assert calls["P"] == calls["C"] + code["native_scalefactors"]
                assert calls["C"] == calls["E"] == calls["R"] and code["native_scalefactors"] == 0
                assert not code["native_incomplete"]
                headers = [tuple(map(int, x.split()[1:])) for x in tested_modes["probe"].splitlines() if x.startswith("HEADER ")]
                packets = [x for x in stock[1] if x[0] == "P"]
                frames = [x for x in stock[1] if x[0] == "F"]
                assert calls["H"] == calls["S"] == len(packets) and len(sides) == len(packets)
                assert calls["R"] == sum(reorder.values())
                assert calls["A"] == (calls["R"] if codec == "mp3" else 0) == sum(alias.values())
                assert all(x[4] == fmt for x in frames), (sample, codec, fmt, frames[:2])
                layouts.append({"sample_format":fmt, "buffer_planes_released": int(stock[1][-1][-1]),
                                "offsets_in_first_planes": sorted({int(x[-1]) for x in frames})})
            def counts(table):
                return {" ".join(map(str, k)): v for k,v in sorted(table.items())}
            if sample.name == "compl.bit":
                assert headers[-1] == (23,192) and packets[-1][1:3] == ["41472","23"] and frames[-1][1] == "1152"
            row["decoders"][codec] = {"packets": len(packets), "frames": len(frames),
                "physical_shorter_than_declared": [{"packet":i+1, "physical_bytes":n, "declared_bytes":d}
                                                    for i,(n,d) in enumerate(headers) if n<d],
                "samples_per_channel": sum(int(x[1]) for x in frames), "interleaved_pcm_bytes":len(stock[2]),
                "cli_pcm_bytes":len(wire),"native_channel_counts":sorted(map(int,native_channels)),
                "pts_first_last":[int(frames[i][5]) for i in (0,-1)], "packet_first_last":[int(packets[i][1]) for i in (0,-1)],
                "time_base": list(map(int, stock[1][0][1:])),
                "packet_skip_discard": [sum(int(x[i]) for x in packets) for i in (-2,-1)],
                "calls":dict(calls), "entropy":code, "reorder_block_mixed_bands": counts(reorder),
                "antialias_block_mixed_boundaries": counts(alias),
                "backstep_max": max(x[1] for x in sides), "packets_reusing_history":sum(x[1]>0 for x in sides),
                "layouts":layouts}
        print(sample.name, "packets",len(packets), "frames",len(frames), flush=True)
        report.append(row)
    return report

def side_refusal(root, sample, temp, cc):
    lib = temp / "direct-side.so"
    run(cc, "-shared", root/"link/mp3_side_info.o", "-o", lib)
    fn = C.CDLL(str(lib)).vive_mp3_side_info
    word = C.c_uint64
    fn.argtypes = [C.c_void_p, C.c_size_t, C.c_void_p, C.c_size_t, C.POINTER(word), C.POINTER(word)]
    fn.restype = C.c_bool
    # Use the first demuxed packet body, not the gapless Info tag.
    first = next(x for x in api(temp/"api-stock", "mp3", "s16", sample, temp, {"VIVE_MPA_ONE":"1"})[1] if x[0]=="P")
    pos, extent = map(int, first[1:3])
    wire = sample.read_bytes()[pos:pos+extent]
    refusals = []
    for length, capacity in [(0,128), (8,128), (37,128), (extent,127)]:
        rows = (C.c_uint8*144)(*([0xa5]*144))
        offset, back = word(0xaabb), word(0xccdd)
        assert not fn(wire, length, C.byref(rows,8),capacity,C.byref(offset),C.byref(back))
        assert bytes(rows) == b"\xa5"*144 and (offset.value,back.value)==(0xaabb,0xccdd)
        refusals.append([length,capacity])
    return refusals


def controls(executables, samples, temp):
    sample = samples/"mpeg1-joint-crc.mp3"
    failures = {"header":"H", "frame-count":"H", "side":"S", "side-offset":"S", "backstep":"S",
                "reorder":"R", "short-reorder":"R", "antialias":"A"}
    ret = {"source_refusals":[], "host_denials":[], "malformed":[], "prior_frames":[], "entropy_refusals":[]}
    for codec,fmt in (("mp3","s16p"),("mp3float","fltp")):
        stock_one = api(executables["stock"],codec,fmt,sample,temp,{"VIVE_MPA_ONE":"1"})
        # Exercise every failure at its actual registered call site. Long and short
        # granules share a packet, so short-only failure occurs on its third reorder.
        for fault, stage in failures.items():
            if stage=="A" and codec=="mp3float":
                continue
            witnessed = []
            for mode in ("probe","sanitize"):
                if mode not in executables:
                    continue
                a=api(executables[mode],codec,fmt,sample,temp,{"VIVE_MPA_ONE":"1","VIVE_MPA_FAIL":fault})
                calls=stats(a[3])[0]
                assert a[0]==23 and a[1][-1][2:]==["1","0","0","0"] and not a[2]
                assert calls["H"] == 1 and calls[stage] == (3 if fault=="short-reorder" else 1)
                if stage == "H": assert not calls["S"]
                if stage == "S": assert not calls["R"]
                if stage == "R" and fault!="short-reorder": assert not calls["A"]
                witnessed.append([dict(calls),int(a[1][-1][1])])
            assert all(x==witnessed[0] for x in witnessed)
            ret["source_refusals"].append({"codec":codec,"fault":fault,"calls":witnessed[0][0],"error":witnessed[0][1]})
        for fault,stage in [("scale-plan","P"),("scale-bits","P"),("scale","C"),("scale-next","C"),
                            ("scale-preflag","C"),("huff-pair","pair"),("huff-quad","quad"),
                            ("huff-next","any"),("huff-symbol","any"),("huff-complete","any"),("huff-lane","any"),("huff-pair-lane","pair"),
                            ("huff-incomplete-count","any"),("exponents","E"),("exponents-count","E")]:
            outcomes=[]
            for mode in ("probe","sanitize"):
                if mode not in executables: continue
                a=api(executables[mode],codec,fmt,sample,temp,{"VIVE_MPA_ONE":"1","VIVE_MPA_FAIL":fault})
                calls=stats(a[3])[0]; info=entropy(a[3]); books=info["book_calls"]
                assert a[0]==23 and a[1][-1][2:]==["1","0","0","0"] and not a[2]
                assert calls["H"]==calls["S"]==1
                if stage=="pair":
                    assert calls["P"]==calls["C"]==3 and calls["R"]==2
                else:
                    assert calls["P"]==1 and not calls["R"]
                if stage=="P": assert not calls["C"] and not books
                elif stage=="C": assert calls["C"]==1 and not calls["E"] and not books
                elif stage=="E": assert calls["E"]==1 and not books
                elif stage=="pair": assert sum(v for k,v in books.items() if k<32)==1
                elif stage=="quad": assert sum(v for k,v in books.items() if k>=32)==1
                else: assert sum(books.values())==1
                assert not info["native_scalefactors"] and not info["native_incomplete"]
                outcomes.append({"calls":dict(calls),"books":books,"codec":codec,"fault":fault,"error":int(a[1][-1][1])})
            assert all(x==outcomes[0] for x in outcomes)
            ret["entropy_refusals"].append(outcomes[0])
        for mode,exe in executables.items():
            a=api(exe,codec,fmt,sample,temp,{"VIVE_MPA_ONE":"1","VIVE_MPA_DENY_FRAME":"1"})
            assert a[0]==23 and a[1][-1][1:]==["-12","1","0","0","0"] and not a[2] and "HOST DENIED" in a[3]
            if mode in ("probe","sanitize"):
                calls=stats(a[3])[0]
                assert calls==({"H":1,"S":1,"P":4,"C":4,"E":4,"R":4,"A":4} if codec=="mp3" else {"H":1,"S":1,"P":4,"C":4,"E":4,"R":4})
            ret["host_denials"].append([codec,mode])
        original = api(executables["stock"],codec,fmt,sample,temp)
        frames = [x for x in original[1] if x[0]=="F"][:2]
        width=2 if codec=="mp3" else 4
        end=sum(int(x[1])*int(x[2])*width for x in frames)
        for mode in ("probe","sanitize"):
            if mode not in executables:
                continue
            a=api(executables[mode],codec,fmt,sample,temp,{"VIVE_MPA_FAIL":"side","VIVE_MPA_FAIL_FRAME":"3"})
            assert a[0]==23 and a[1][-1][2:4]==["3","2"] and [x for x in a[1] if x[0]=="F"]==frames
            assert a[2]==original[2][:end] and stats(a[3])[0]["S"]==3
            ret["prior_frames"].append([codec,mode,2,end])
        for mutation,crc in [(None,"strict"),("crc","warn"),("crc","strict"),("free",None),("big",None),("short",None),
                             ("part-0",None),("part-614",None),("part-3799",None),("bytes-50",None),("bytes-68",None)]:
            env={"VIVE_MPA_ONE":"1"}
            if mutation: env["VIVE_MPA_MUTATE"]=mutation
            if crc: env["VIVE_MPA_CRC"]=crc
            a=api(executables["stock"],codec,fmt,sample,temp,env)
            for mode in executables.keys()-{"stock"}:
                b=api(executables[mode],codec,fmt,sample,temp,env)
                assert a[:3]==b[:3],(mutation,crc,codec,mode,a[:2],b[:2])
                if mode in ("probe","sanitize"):
                    calls=stats(b[3])[0]
                    observed_entropy=entropy(b[3])
                    assert calls["H"]==1
                    if mutation=="short":
                        assert calls=={"H":1} and a[0]==0 and len(a[2])>0
                    elif mutation in ("big","free") or (mutation=="crc" and crc=="strict"):
                        assert not a[2] and a[0]==23
                    elif mutation and mutation.startswith("part-"):
                        assert a[0]==0 and len(a[2])>0
                        if mutation!="part-614": assert entropy(b[3])["native_scalefactors"]>0
                    elif mutation and mutation.startswith("bytes-"):
                        assert a[0]==0 and len(a[2])>0
                        assert sum(observed_entropy["native_incomplete"].values()) == (mutation=="bytes-50")
                    elif mutation=="crc":
                        assert a[2]==stock_one[2] and "CRC mismatch" in b[3]
            ret["malformed"].append({"decoder":codec,"mutation": mutation,"crc":crc,
                "status":a[0],"frames":int(a[1][-1][3]),"pcm_bytes":len(a[2]),"calls":dict(calls),
                "legacy_short_side":int(mutation=="short"), "entropy":observed_entropy})
    return ret


def fate(root,samples):
    results={}
    for mode in ("stock","vive"):
        build=root/mode
        run("make","-j4","SAMPLES="+str(samples),"fate-mp3",cwd=build)
        lines=sorted(x.read_text().split(":",2)[:2] for x in (build/"tests/data/fate").glob("mp3-*.rep"))
        assert len(lines)==8 and all(status=="0" for _,status in lines)
        results[mode]=[name for name,_ in lines]
    return results


def compact_cases(rows):
    cases=[]
    for case in rows:
        fixed, flt = (case["decoders"][key] for key in ("mp3", "mp3float"))
        shared = ("packets", "frames", "samples_per_channel", "time_base", "pts_first_last",
                  "packet_first_last", "packet_skip_discard", "backstep_max", "packets_reusing_history",
                  "physical_shorter_than_declared", "reorder_block_mixed_bands", "entropy", "native_channel_counts")
        assert all(fixed[key]==flt[key] for key in shared)
        cases.append({"input":case["input"], **{key:fixed[key] for key in shared},
                      "fixed_antialias_block_mixed_boundaries":fixed["antialias_block_mixed_boundaries"],
                      "decoders":{codec:{key:case["decoders"][codec][key] for key in
                                 ("calls","layouts","interleaved_pcm_bytes","cli_pcm_bytes")} for codec in ("mp3","mp3float")}})
    return cases


def receipt(checks):
    record={key:value for key,value in checks.items() if key not in ("cases","authored","independent_vectors")}
    record["cases"]=compact_cases(checks["cases"])
    record["authored"]=compact_cases(checks["authored"])
    record["independent_vectors"]=compact_cases(checks["independent_vectors"])
    return record


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root",type=Path,default=OUT)
    p.add_argument("--samples",type=Path)
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("--sanitize",action="store_true")
    p.add_argument("--report",type=Path)
    a=p.parse_args()
    root=a.root.resolve()
    samples=(a.samples or OUT.parent/"samples").resolve()
    temp=root/"registered-check"
    temp.mkdir(exist_ok=True)
    exe=clients(root,a.cc,temp,a.sanitize)
    from ports.ffmpeg.mpaudio.scalefactors_check import intensity_fixture
    authored=temp/"authored-samples"
    authored.mkdir(exist_ok=True)
    intensity=authored/"intensity-8khz.mp3"
    intensity.write_bytes(intensity_fixture())
    checks={"ffmpeg": {"version":"8.1.1","git":PIN}, "core_compiler":"e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7",
            "first_registered_checkpoint":"78bab5fbbc8f24fb7b64ce4ca169014918df2c38",
            "prefix_registered_checkpoint":"524b384bf10f9ea8c08067dbd946a468c1e9ab7f",
            "minimp3_fixture_revision":MINIMP3_REV,
            "fate":fate(root,samples),"sanitized_registered_objects":a.sanitize,
            "cases":positives(root,exe,samples,temp),"authored":positives(root,exe,authored,temp,[intensity]),
            "independent_vectors":positives(root,exe,samples,temp,[samples/"minimp3"/n for n in MINIMP3]),
            "controls":controls(exe,samples,temp),
            "direct_side_refusal_length_capacity":side_refusal(root,samples/"mpeg1-joint-crc.mp3",temp,a.cc)}
    extra=checks["authored"][0]["decoders"]["mp3"]["entropy"]
    assert extra["scalefactors"]["intensity_right"]==9 and set(extra["book_calls"])=={1}
    raw=temp/"results.json"
    raw.write_text(json.dumps(checks,indent=2)+"\n")
    if a.report:
        a.report.write_text(json.dumps(receipt(checks),indent=2)+"\n")
    print(a.report or raw)
