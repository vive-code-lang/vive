#!/usr/bin/env python3
"""Observe standalone WAVE INFO allocation, executable size and complete file/pipe output."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
SMALL = (("empty-replaces-value", False, False, True), ("nonzero-physical-pad", True, False, False),
         ("pipe-buffer-32707", False, True, True), ("pipe-buffer-32708", False, True, True),
         ("large-replaced-and-surviving", True, True, False), ("scatter-0", False, False, True),
         ("scatter-0", True, True, True))


def outputs(info, cache, directory, full):
    fixtures = info.fixtures()
    programs = {name:cache / name / "vive-ffmpeg" for name in ("release","san")}
    if full:
        programs["prior"] = cache / "prior/product/vive-ffmpeg"
    programs = {"stock":cache / "stock/ffmpeg", **programs}
    cases = product(fixtures, (False,True), (False,True), (False,True)) if full else SMALL
    rows = []
    for label, stdin, stdout, exact in cases:
        folder = directory / label
        folder.mkdir(exist_ok=True)
        source = folder / "in.wav"
        data = fixtures[label]
        source.write_bytes(data)
        route = f"{'stdin' if stdin else 'file'}-{'stdout' if stdout else 'file'}-{'exact' if exact else 'default'}"
        streams = {}
        for role, app in programs.items():
            dest = folder / f"{route}-{role}.wav"
            dest.unlink(missing_ok=True)
            streams[role] = info.transcode(app, source, data, dest, stdin, stdout, exact)
        if not streams["stock"] == streams["release"] == streams["san"]:
            raise ValueError(f"{label}/{route} changed the complete stock WAVE output")
        declared_list = next((int.from_bytes(chunk[4:8],"little") for tag,chunk in info.riff_chunks(streams["stock"])
                              if tag == b"LIST" and chunk[8:12] == b"INFO"), None)
        row = {"input":label, "route":route, "input_bytes":len(data), "output_bytes":len(streams["stock"]),
               "list_length_wire":declared_list}
        if full:
            row["prior_matches"] = streams["prior"] == streams["stock"]
        rows.append(row)
    return rows


def process_info(volume, cache, directory):
    app = cache / "release/vive-ffmpeg"
    source = directory / "large-replaced-and-surviving/in.wav"
    dest = directory / "process.wav"
    argv = [app, *volume.args(source, dest, "0.5", True)]
    reference = directory / "large-replaced-and-surviving/file-file-exact-stock.wav"
    gdb_script = directory / "info.gdb"
    gdb_script.write_text('set pagination off\nbreak vive_wav_info_encode\ncommands\nsilent\n'
                          'printf "WAVE_INFO %lu %lu\\n", $rsi, $rcx\ncontinue\nend\nrun\n')
    gdb = subprocess.run(["gdb","--batch","-x",gdb_script,"--args",*argv], check=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout
    (directory / "gdb.log").write_text(gdb)
    calls = re.findall(r"^WAVE_INFO (\d+) (\d+)$", gdb, re.M)
    if len(calls) != 1 or dest.read_bytes() != reference.read_bytes():
        raise ValueError("the debugger did not observe the one complete stock-equivalent encoder call")
    dest.unlink()
    trace = directory / "process.strace"
    subprocess.run(["strace","-f","-e","trace=execve,clone,clone3,fork,vfork","-o",trace,*argv],check=True)
    if dest.read_bytes() != reference.read_bytes():
        raise ValueError("the traced command changed the complete WAVE output")
    traced = trace.read_text()
    libraries = re.findall(r"\(NEEDED\).*?\[([^]]+)\]",subprocess.check_output(["readelf","-d",app],text=True))
    symbols = subprocess.check_output(["nm","-g",app],text=True).splitlines()
    return {"gdb_encoder_calls":len(calls),"gdb_input_capture_bytes":int(calls[0][0]),
            "gdb_output_capacity_bytes":int(calls[0][1]),"exec_calls":len(re.findall(r"\bexecve\(",traced)),
            "child_processes":len(re.findall(r"\b(?:fork|vfork|clone|clone3)\(",traced)),
            "elf_needed":libraries,"global_ffmpeg_media_symbols":[s.split()[-1] for s in symbols if
            re.match(r"(avcodec_|avformat_|avfilter_|sws_|swr_)",s.split()[-1])]}


def observe(cache, root, full, history):
    sys.path.insert(0,str(cache / "sources/provider/ports/ffmpeg/wave"))
    import info_check as info
    import volume_pipeline as volume
    rows = outputs(info, cache, root, full)
    result = {"source":history["source"],"issuer":history["compiler"],"ffmpeg":history["ffmpeg_source"],
              "profiles":{}, "complete_INFO_comparisons_per_profile":len(rows), "outputs":rows}
    by_input = {item["input"]:item for item in history["cases"]}
    archived_routes = {"file-file-exact":"file_to_file_bitexact", "file-stdout-exact":"file_to_stdout_bitexact",
                       "stdin-stdout-exact":"stdin_to_stdout_bitexact"}
    for row in rows:
        original = by_input[row["input"]]
        if row["route"] in archived_routes:
            wire = original[archived_routes[row["route"]]]
            if (row["output_bytes"],row["list_length_wire"]) != (wire["physical_bytes"],wire["list_length_wire"]):
                raise ValueError(f"{row['input']}/{row['route']} changed the original wire extents")
    stock = cache / "stock/ffmpeg"
    if full:
        for label, record in by_input.items():
            group = [row for row in rows if row["input"] == label]
            if (len(group), sum(row["prior_matches"] for row in group)) != (record["route_matches"], record["prior_matches"]):
                raise ValueError(f"{label} changed the earlier application comparison cohort")
        prior = sum(row["prior_matches"] for row in rows)
        if prior != history["earlier_application_matched"]:
            raise ValueError("the original 2e61fd66 comparison cohort changed")
        result["prior_INFO_matches"] = prior
        reference, stock_held = volume.held_pipe(stock)
        (root/"held-stock.wav").write_bytes(reference)
    for name in ("release","san"):
        program = cache / name / "vive-ffmpeg"
        allocations = info.custody(cache / name / "info-alloc",root)
        (root/(name+"-info-allocations.json")).write_bytes((root/"info-allocations.json").read_bytes())
        if allocations != history["builds"][name]["allocations"]:
            raise ValueError(f"{name} changed the original successful allocation or refusal observations")
        profile = {"binary_bytes":program.stat().st_size,"archived_binary_bytes":history["builds"][name]["binary_bytes"],
                   "allocations":allocations}
        if full:
            earlier = root / ("earlier-"+name)
            earlier.mkdir()
            controls = volume.checked(SimpleNamespace(stock=stock,app=program,out=earlier))
            actual, held = volume.held_pipe(program)
            if actual != reference or len(controls) != 64:
                raise ValueError(f"{name} changed an original WAVE command or held-open stream")
            (root / ("held-"+name+".wav")).write_bytes(actual)
            profile["earlier_wave_controls"] = controls
            profile["held_open_stdin"] = {"stock":stock_held,"vive":held}
        result["profiles"][name] = profile
    if full:
        observed = process_info(volume, cache, root)
        expected = history["process"]
        if dict(observed,elf_needed=sorted(observed["elf_needed"])) != dict(expected,elf_needed=sorted(expected["elf_needed"])):
            raise ValueError(f"standalone process observations differ from the original: {observed}")
        result["process"] = observed
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=ROOT/".research-cache/ffmpeg/wave-info")
    p.add_argument("--history", action="store_true")
    p.add_argument("--full", action="store_true")
    p.add_argument("--artifacts", type=Path)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    history = json.loads((HERE / "history.json").read_text())
    if args.history:
        result = history
    else:
        os.environ["ASAN_OPTIONS"] = "detect_leaks=1:halt_on_error=1"
        os.environ["UBSAN_OPTIONS"] = "halt_on_error=1"
        with tempfile.TemporaryDirectory() as temporary:
            root = (args.artifacts or Path(temporary)).resolve()
            root.mkdir(parents=True,exist_ok=True)
            result = observe(args.cache.resolve(),root,args.full,history)
            (root/"report.json").write_text(json.dumps(result,indent=2)+"\n")
    data = json.dumps(result,indent=2)+"\n"
    if args.output:
        args.output.write_text(data)
    else:
        print(data,end="")


if __name__ == "__main__":
    main()
