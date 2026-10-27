"""Qualify explicit fixed MP3→S16 dispatch, hybrid selection and destination custody."""
import argparse
import json
import os
from pathlib import Path
import selectors
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))
from client_check import SAN, cli, corpus, extra_samples, oracle, run_input
from fixed_build import EXPORTS, build
from scalefactors_check import intensity_fixture
from stereo_registered_check import joint_fixture
from ports.ffmpeg.mpaudio.check import link_flags
from ports.ffmpeg.upstream.build import CACHE, PIN

CUSTODY_ROUTES = ((None, "s16le"), ("mp3float", "f32le"), ("mp3", "f32le"), ("mp3", "s16le"))

DISPATCH = '''#include "fixed_command.h"
#ifdef LINK_HYBRID
#include "command.h"
#endif
int main(int argc, char **argv) {
    if (mpa_fixed_command_requested(argc,argv)) return mpa_fixed_command(argc,argv);
#ifdef LINK_HYBRID
    if (mpa_command_requested(argc,argv)) return mpa_command(argc,argv);
#endif
    return 2;
}
'''


def commands(a):
    exports = a.out/"exports"
    build(a.native_c.resolve(), exports, a.cc, a.sanitize)
    flags = [a.cc, "-std=c11", "-O2", *(SAN if a.sanitize else ()), "-I", HERE, "-I", ROOT/"core/runtime"]
    shared = a.out/"common-output.o"
    subprocess.run([*flags, "-ffunction-sections", "-fdata-sections", "-Dmain=other_commands", "-c",
                    HERE.parent/"main.c", "-o", shared], check=True)
    dispatch = a.out/"dispatch.c"
    dispatch.write_text(DISPATCH)
    src = [dispatch, shared, *(HERE/(name + ".c") for name in ("command_args", "fixed_command", "fixed", "spectrum", "stream")),
           exports/"fixed_tables.c", *(exports/(name + ".c") for names in EXPORTS.values() for name in names)]
    gc = "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--gc-sections"
    pure = a.out/"fixed-only-command"
    subprocess.run([*flags, gc, *src, "-o", pure], check=True)
    # Compile the very same public dispatcher with the optional FFmpeg inputs.
    ff = a.registered/"vive"
    all_modes = a.out/"paired-command"
    libs = [ff/f"lib{lib}/lib{lib}.a" for lib in ("avformat", "avcodec", "swresample", "avutil")]
    subprocess.run([*flags, gc, "-DLINK_HYBRID", "-I", ff, "-I", (ff/"src").resolve(), *src, HERE/"client.c",
                    HERE/"command.c", *libs, "-L" + str(a.registered/"link"), *link_flags(ff), "-o", all_modes], check=True)
    return pure, all_modes


def media_symbols(executable):
    names = (line.split()[-1].lstrip("_") for line in
             subprocess.check_output(["nm", "-g", str(executable)], text=True).splitlines() if line.split())
    return sorted(name for name in names if name.startswith(("avcodec_", "avformat_", "avio_", "av_", "swr_", "ff_mpa_")))


def fixture_list(a):
    inputs = corpus(a.samples)
    if a.lame:
        inputs += extra_samples(a.out, a.lame)
    for name, data in (("lsf-intensity", intensity_fixture()), ("joint-mpeg1", joint_fixture(False)), ("joint-lsf", joint_fixture(True))):
        path = a.out/(name + ".mp3")
        path.write_bytes(data)
        inputs.append(path)
    mixed = a.samples/"minimp3/l3-he_mode.bit"
    if mixed.exists():
        inputs.append(mixed)
    return inputs


def fixed_inputs(a, apps, inputs):
    rows = []
    for path in inputs:
        row = {"input":path.name}
        for pipe in (False, True):
            wire = cli(a.registered/"stock/ffmpeg", path, pipe, ["-f", "s16le", "pipe:1"], ["-c:a", "mp3"])
            wire.check_returncode()
            args = ["-f", "mp3", "-c:a", "mp3", "-i", "pipe:0" if pipe else path, "-map", "0:a:0", "-c:a",
                    "pcm_s16le", "-f", "s16le", "pipe:1"]
            for app in apps:
                res = run_input([app, *args], path, pipe)
                assert res.returncode == 0 and res.stdout == wire.stdout, (app.name,path.name,pipe,len(res.stdout),len(wire.stdout),res.stderr[-350:])
                assert b"standalone-checked (mp3)" in res.stderr and b"registered-hybrid" not in res.stderr
            row["pipe_bytes" if pipe else "file_bytes"] = len(wire.stdout)
        rows.append(row)
    return rows


def selection(a, pure, paired, path):
    rows=[]
    cases = [([], "s16le", None, "registered-hybrid"), ([], "f32le", None, "registered-hybrid"),
             (["-c:a", "mp3float"], "s16le", "mp3float", "registered-hybrid"),
             (["-c:a", "mp3float"], "f32le", "mp3float", "registered-hybrid"),
             (["-c:a", "mp3"], "f32le", "mp3", "registered-hybrid"),
             (["-c:a", "mp3"], "s16le", "mp3", "standalone-checked"),
             (["-c:a", "mp3", "-c:a", "mp3float"], "s16le", "mp3float", "registered-hybrid"),
             (["-c:a", "mp3float", "-c:a", "mp3"], "s16le", "mp3", "standalone-checked"),
             (["-acodec", "mp3"], "s16le", "mp3", "standalone-checked"),
             (["-codec:a", "mp3"], "s16le", "mp3", "standalone-checked"),
             (["-codec", "mp3float", "-c:a:0", "mp3"], "s16le", "mp3", "standalone-checked"),
             (["-c:0", "mp3", "-codec:a:0", "mp3float"], "s16le", "mp3float", "registered-hybrid")]
    for decoder_args, fmt, decoder, route in cases:
        expected = cli(a.registered/"stock/ffmpeg", path, False, ["-f", fmt, "pipe:1"], decoder_args)
        expected.check_returncode()
        args = [*decoder_args, "-f", "mp3", "-i", path, "-f", fmt, "-"]
        for app in paired:
            res = subprocess.run([app, *args], capture_output=True)
            label = f"{route} ({decoder or 'mp3float'})".encode()
            assert res.returncode == 0 and res.stdout == expected.stdout and label in res.stderr
        row={"input_codec_options":decoder_args,"raw":fmt,"paired_route":route}
        if pure:
            solo = subprocess.run([pure, *args], capture_output=True)
            if route == "standalone-checked":
                assert (solo.returncode, solo.stdout) == (0, expected.stdout)
            else:
                assert solo.returncode == 2 and not solo.stdout
            row["fixed_only_status"]=solo.returncode
        rows.append(row)
    return rows


def format_precedence(paired, path, linked=True):
    records = []
    for before, after, expected in ((["wav", "mp3"], ["f32le", "s16le"], "standalone-checked"),
                                    (["mp3"], ["s16le", "f32le"], "registered-hybrid"),
                                    (["mp3", "wav"], ["s16le"], None)):
        source = [value for fmt in before for value in ("-f", fmt)]
        output = [value for fmt in after for value in ("-f", fmt)]
        res = subprocess.run([paired, *source, "-c:a", "mp3", "-i", path, *output, "-"], capture_output=True)
        if not linked and expected == "registered-hybrid": expected = None
        if expected:
            assert res.returncode == 0 and expected.encode() in res.stderr
        else:
            assert res.returncode == 2 and not res.stdout
        records.append({"input_formats":before,"output_formats":after,"mp3_route":expected})
    return records


def rate_change(a, apps):
    first = a.samples/"mp3-conformance/he_32khz.bit"
    second = a.samples/"mp3-conformance/he_48khz.bit"
    path = a.out/"rate-switch.mp3"
    path.write_bytes(first.read_bytes()+second.read_bytes())
    rows = []
    for pipe in (False, True):
        args = ["-c:a", "mp3"]
        raw = ["-f", "s16le", "pipe:1"]
        prefix = cli(a.registered/"stock/ffmpeg", first, pipe, raw, args)
        stock = cli(a.registered/"stock/ffmpeg", path, pipe, raw, args)
        prefix.check_returncode(); stock.check_returncode()
        assert len(stock.stdout) > len(prefix.stdout) and stock.stdout.startswith(prefix.stdout)
        for app in apps:
            res = run_input([app, *args, "-f", "mp3", "-i", "pipe:0" if pipe else path, *raw], path, pipe)
            assert res.returncode == 1 and res.stdout == prefix.stdout and b"standalone-checked" in res.stderr
        rows.append({"transport":"pipe" if pipe else "file","source_rates":[32000,48000],
                     "fixed_status":1,"retained_prefix_bytes":len(prefix.stdout),"stock_resampled_bytes":len(stock.stdout)})
    return rows


def custody(a, app, path):
    original = path.read_bytes()
    src = a.out/"custody-input.mp3"
    src.write_bytes(original)
    dest = a.out/"custody.pcm"
    args = ["-f", "mp3", "-c:a", "mp3", "-i", src, "-f", "s16le"]
    dest.write_bytes(b"existing")
    for flags in ([], ["-n"], ["-y", "-n"], ["-n", "-y"]):
        res = subprocess.run([app, *flags, *args, dest], capture_output=True)
        assert res.returncode and dest.read_bytes() == b"existing"
    for pipe in (False, True):
        args = ["-f", "mp3", "-c:a", "mp3", "-i", "pipe:0" if pipe else "file:" + str(src), "-f", "s16le"]
        dest.write_bytes(b"replace me")
        res = run_input([app, "-y", *args, "file:" + str(dest)], src, pipe)
        wire = cli(a.registered/"stock/ffmpeg", src, pipe, ["-f", "s16le", "pipe:1"], ["-c:a", "mp3"])
        assert res.returncode == 0 and dest.read_bytes() == wire.stdout and not res.stdout
    args = ["-f", "mp3", "-c:a", "mp3", "-i", src, "-f", "s16le"]
    aliases = []
    for name in ("same", "hard-link", "symlink", "stdout"):
        alias = a.out/("fixed-output-" + name)
        alias.unlink(missing_ok=True)
        if name == "hard-link": os.link(src, alias)
        if name == "symlink": alias.symlink_to(src)
        if name == "stdout":
            with src.open("ab") as output:
                res = subprocess.run([app, "-y", *args, "pipe:1"], stdout=output, stderr=subprocess.PIPE)
        else:
            res = subprocess.run([app, "-y", *args, src if name == "same" else alias], capture_output=True)
        assert res.returncode == 1 and src.read_bytes() == original
        aliases.append(name)
    bad = a.out/"invalid.mp3"
    dest.write_bytes(b"retained on invalid input")
    refused=[]
    _, packets, _ = oracle(a.registered, path, False)
    invalid_granule = bytearray(original)
    side = packets[0][0] + 6
    invalid_granule[side+4] = 255
    invalid_granule[side+5] |= 128
    for kind, data in (("empty", b""), ("short header", original[:3]), ("non-audio", b"No MPEG audio"),
                       ("first packet invalid big_values", invalid_granule)):
        bad.write_bytes(data)
        for pipe in (False, True):
            res = run_input([app,"-y","-c:a","mp3","-f","mp3","-i","-" if pipe else bad,"-f","s16le",dest],bad,pipe)
            assert res.returncode == 1 and dest.read_bytes() == b"retained on invalid input"
            refused.append([kind, "pipe" if pipe else "file"])
    return {"preserved_aliases":aliases,"early_refusals_preserve_output":refused,"existing_output":"preserved without -y or with conflicting overwrite flags"}


def held_writer(a, app, path):
    _, packets, frames = oracle(a.registered, path, True)
    end = packets[0][0] + packets[0][1]
    n = frames[0][0]*frames[0][1]*2
    stock = cli(a.registered/"stock/ffmpeg", path, True, ["-f","s16le","pipe:1"], ["-c:a","mp3"])
    data = path.read_bytes()
    with subprocess.Popen([app,"-v","error","-c:a","mp3","-f","mp3","-i","pipe:0","-f","s16le","-"],
                          stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,bufsize=0) as proc:
        try:
            with selectors.DefaultSelector() as events:
                events.register(proc.stdout,selectors.EVENT_READ)
                proc.stdin.write(data[:end-1]); assert not events.select(.12)
                proc.stdin.write(data[end-1:end]); assert events.select(5)
                first = bytearray()
                while len(first) < n:
                    part = os.read(proc.stdout.fileno(), n - len(first))
                    assert part
                    first.extend(part)
                assert first == stock.stdout[:n] and proc.poll() is None
                proc.stdin.write(data[end:end+8]); proc.stdin.close()
                assert proc.wait(5) == 1 and not proc.stdout.read()
        finally:
            if proc.poll() is None: proc.kill()
    return {"first_complete_packet_end":end,"presented_pcm_bytes_before_eof":n,"subsequent_truncation_status":1}


def report_path(path):
    return str(path.relative_to(CACHE) if path.is_relative_to(CACHE) else path)


def central_fixed(a, app):
    sources = fixture_list(a)
    symbols = media_symbols(app)
    assert not symbols
    rows=selection(a,app,[],sources[0])
    for r in rows:
        r.pop("paired_route")
        r["observed_app_route"] = "standalone-checked" if not r["fixed_only_status"] else "unavailable"
    return {"ffmpeg_revision":PIN,"full_app_checked":True,"application":report_path(app),
            "application_profile":"standalone without linked FFmpeg", "avcodec_format_util_swr_symbols":symbols,
            "fixed_matches":fixed_inputs(a,[app],sources),"selection":rows,
            "format_precedence":format_precedence(app,sources[0],linked=False),
            "custody":custody(a,app,sources[0]),"rate_change":rate_change(a,[app]),
            "open_writer":held_writer(a,app,sources[0]),
            "fully_trimmed":fully_trimmed(a,app,sources[0],[("mp3","s16le")])}


def hybrid_protection(a, app, path):
    _, packets, _ = oracle(a.registered, path, False)
    survivor = b"existing destination"
    dest = a.out / "protected.pcm"
    checks = []
    for number in (1, 3):
        data = bytearray(path.read_bytes())
        # The protected stereo fixture has a two-byte CRC before side information.
        side = packets[number - 1][0] + 6
        data[side + 4] = 255
        data[side + 5] |= 128
        invalid = a.out / f"bad-granule-{number}.mp3"
        invalid.write_bytes(data)
        for pipe in (False, True):
            for decoder, fmt in CUSTODY_ROUTES:
                codec = ["-c:a", decoder] if decoder else []
                ref = cli(a.registered / "stock/ffmpeg", invalid, pipe, ["-f", fmt, "pipe:1"],
                          ["-xerror", *codec])
                assert ref.returncode and bool(ref.stdout) == (number == 3)
                args = [app, "-v", "error", "-y", *codec, "-f", "mp3", "-i",
                        "pipe:0" if pipe else invalid, "-f", fmt]
                streamed = run_input([*args, "pipe:1"], invalid, pipe)
                assert streamed.returncode == 1 and streamed.stdout == ref.stdout
                for existing in (True, False):
                    if existing:
                        dest.write_bytes(survivor)
                    else:
                        dest.unlink(missing_ok=True)
                    res = run_input([*args, dest], invalid, pipe)
                    assert res.returncode == 1 and not res.stdout
                    actual = dest.read_bytes() if dest.exists() else None
                    expected = ref.stdout if number == 3 else (survivor if existing else None)
                    assert actual == expected, (number, pipe, decoder, fmt, existing, actual)
                    checks.append({"invalid_packet": number, "input": "pipe" if pipe else "file",
                                   "decoder": decoder or "default", "raw": fmt, "status": res.returncode,
                                   "destination_existed": existing, "streamed_pcm_bytes": len(ref.stdout),
                                   "destination_bytes": len(actual) if actual is not None else None})
    return checks


def fully_trimmed(a, app, path, routes):
    # Retain two complete MPEG-1 frames after the Info header. Its 2,304 samples
    # are all encoder delay, so a valid stream reaches EOF before emitting PCM.
    _, packets, _ = oracle(a.registered, path, False)
    end = packets[1][0] + packets[1][1]
    data = bytearray(path.read_bytes()[:end])
    info = data.index(b"Info")
    lame = data.index(b"LAME", info)
    data[info + 8:info + 12] = (2).to_bytes(4, "big")
    data[info + 12:info + 16] = end.to_bytes(4, "big")
    decoder_delay = 529
    data[lame + 21:lame + 24] = (((2304 - decoder_delay) << 12) | decoder_delay).to_bytes(3, "big")
    source = a.out / "fully-trimmed.mp3"
    source.write_bytes(data)
    single = a.out / "trimmed-single-packet.mp3"
    single.write_bytes(data[:packets[0][0] + packets[0][1]])
    stock = a.registered / "stock/ffmpeg"
    rows = []
    for pipe in (False, True):
        _, clipped, frames = oracle(a.registered, source, pipe)
        assert len(clipped) == 2 and clipped[0][5] == 2304 and not frames
        for decoder, fmt in routes:
            codec = ["-c:a", decoder] if decoder else []
            for clip, valid in ((source, True), (single, False)):
                args = ["-v", "error", "-y", *codec, "-f", "mp3", "-i", "pipe:0" if pipe else clip, "-f", fmt]
                for existing in (True, False):
                    for binary in (stock, app):
                        dest = a.out / "trimmed.pcm"
                        if existing:
                            dest.write_bytes(b"previous output")
                        else:
                            dest.unlink(missing_ok=True)
                        res = run_input([binary, *args, dest], clip, pipe)
                        assert (res.returncode == 0) == valid and not res.stdout, (binary, clip, pipe)
                        actual = dest.read_bytes() if dest.exists() else None
                        assert actual == (b"" if valid else b"previous output" if existing else None)
                    rows.append({"input": "pipe" if pipe else "file", "decoder": decoder or "default",
                                 "raw": fmt, "packets": 2 if valid else 1, "destination_existed": existing,
                                 "destination_bytes": len(actual) if actual is not None else None})
    return rows


def linked_app(a, app):
    samples=fixture_list(a)
    rows=[]
    for path in samples:
        row={"input":path.name}
        for pipe in (False,True):
            source="pipe:0" if pipe else path
            clock,packets,frames=oracle(a.registered,path,pipe)
            assert (clock,packets,frames)==oracle(a.registered,path,pipe,a.linked_libraries/"ffprobe")
            for decoder in (None,"mp3","mp3float"):
                for fmt in ("s16le","f32le"):
                    codec=["-c:a",decoder] if decoder else []
                    route="standalone-checked" if (decoder,fmt)==("mp3","s16le") else "registered-hybrid"
                    output=["-c:a","pcm_"+fmt,"-f",fmt,"pipe:1"]
                    res=run_input([app,"-f","mp3",*codec,"-i",source,*output],path,pipe)
                    ref=cli(a.registered/"stock/ffmpeg",path,pipe,output,codec)
                    assert res.returncode==ref.returncode==0 and res.stdout==ref.stdout, (path.name,pipe,decoder,fmt)
                    assert f"{route} ({decoder or 'mp3float'})".encode() in res.stderr
            row["pipe" if pipe else "file"]={"packets":len(packets),"frames":len(frames),"s16_bytes":sum(f[0]*f[1]*2 for f in frames),
                "first_pts":frames[0][3],"last_pts":frames[-1][3],"time_base":clock[:2]}
        rows.append(row)
    checks=hybrid_protection(a,app,samples[0])
    return {"ffmpeg_revision":PIN,"full_app_checked":True,"application":report_path(app),
            "library_build":report_path(a.linked_libraries),"application_profile":"linked registered and standalone fixed",
            "source_clock_check":"stock and linked-library ffprobe packet stream and frame records, raw CLI PCM separately verified",
            "all_decoder_output_pcm_comparisons":len(samples)*2*3*2,"inputs":rows,"selection":selection(a,None,[app],samples[0]),
            "format_precedence":format_precedence(app,samples[0]),"fixed_custody":custody(a,app,samples[0]),
            "fixed_rate_change":rate_change(a,[app]),"open_writer":held_writer(a,app,samples[0]),
            "bad_packet_destinations":checks,
            "fully_trimmed":fully_trimmed(a,app,samples[0],CUSTODY_ROUTES)}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--registered",type=Path,default=CACHE/"mpaudio-registered/layer3")
    p.add_argument("--samples",type=Path,default=CACHE/"mpaudio-registered/samples")
    p.add_argument("--out",type=Path,default=CACHE/"mpaudio-fixed-command")
    p.add_argument("--native-c",type=Path,default=ROOT/"core/.lake/build/bin/nativeC")
    p.add_argument("--app",type=Path,help="check an existing complete vive-ffmpeg")
    p.add_argument("--app-only",action="store_true",help="check only the supplied standalone app, without building other commands")
    p.add_argument("--linked-libraries",type=Path,help="qualify --app-only as a linked application using this exact FFmpeg build")
    p.add_argument("--lame",help="LAME 3.100 shared library for complete rate/channel coverage")
    p.add_argument("--cc",default=os.environ.get("CC","cc"));p.add_argument("--sanitize",action="store_true")
    p.add_argument("--report",type=Path);a=p.parse_args()
    a.out,a.samples,a.registered=a.out.resolve(),a.samples.resolve(),a.registered.resolve()
    a.out.mkdir(parents=True,exist_ok=True)
    if a.app_only:
        if not a.app: p.error("--app-only requires --app")
        if a.linked_libraries: a.linked_libraries=a.linked_libraries.resolve()
        report=linked_app(a,a.app.resolve()) if a.linked_libraries else central_fixed(a,a.app.resolve())
        (a.report or a.out/"fixed-command-main.json").write_text(json.dumps(report,indent=2)+"\n")
        if a.linked_libraries:
            print("Complete linked app matched",report["all_decoder_output_pcm_comparisons"],"PCM comparisons")
        else: print("Complete standalone app matched",2*len(report["fixed_matches"]),"file/pipe inputs")
        return
    pure,paired=commands(a)
    foreign_symbols = media_symbols(pure)
    assert not foreign_symbols
    paired_apps = [paired] + ([a.app.resolve()] if a.app else [])
    sources=fixture_list(a)
    report={"ffmpeg_revision":PIN,"sanitized_commands":a.sanitize,"full_app_checked":bool(a.app),
            "fixed_only_ffmpeg_libraries":[], "fixed_only_avcodec_format_util_swr_symbols":foreign_symbols,
            "checked_entrypoints":[name for names in EXPORTS.values() for name in names],
            "fixed_matches":fixed_inputs(a,[pure,*paired_apps],sources),
            "selection":selection(a,pure,paired_apps,sources[0]),"format_precedence":format_precedence(paired,sources[0]),
            "rate_change":rate_change(a,[pure,*paired_apps]),"custody":custody(a,paired_apps[-1],sources[0]),
            "held_writer":held_writer(a,paired_apps[-1],sources[0]),
            "bad_packet_destinations":hybrid_protection(a,paired_apps[-1],sources[0]),
            "fully_trimmed":fully_trimmed(a,paired_apps[-1],sources[0],CUSTODY_ROUTES)}
    (a.report or a.out/"fixed-command.json").write_text(json.dumps(report,indent=2)+"\n")
    print("Matched",2*len(sources),"file/pipe inputs; checked",len(report["selection"]),"decoder/output routes")


if __name__=='__main__': main()
