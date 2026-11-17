"""Compare HEVC metadata filtering on standalone NAL packets and complete pictures."""
import argparse
from io import BytesIO
import json
from pathlib import Path
import re
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_client

START = bytes.fromhex("00000001")
MARK = re.compile(rb"\x00\x00\x00?\x01")
DELTA = "DELTAQP_A_BRCM_4"
TEMPORAL = "TSCL_A_VIDYO_5"


def nals(data):
    return MARK.split(data)[1:]


def kind(nal):
    return (nal[0] >> 1) & 63


def annexb(units):
    return b"".join(START + unit for unit in units)


def synthetic(kind, rbsp=b"", tid=1):
    return bytes([kind << 1, tid]) + rbsp


def public_case(client, path, ps, spec, tape):
    args = [client, "hevc", "hevc_metadata=aud=" + spec, path, "single", ps, tape]
    summary = json.loads(subprocess.check_output(args))
    trace = tape.read_bytes()
    reader = BytesIO(trace)

    def number():
        return struct.unpack("=q", reader.read(8))[0]

    def blob():
        return reader.read(number())

    if number() or number():
        raise ValueError("public filter did not initialize")
    blob()
    if number() >= 0 or number():
        raise ValueError("receive-before-send or input submission failed")
    if number() < 0:
        return trace, None, summary
    props = tuple(number() for _ in range(7))
    data = blob()
    side = [(number(), blob()) for _ in range(number())]
    if props != (93, 91, 3, 1001, 0, 2, 1) or bytes.fromhex("fa00ff") not in [v for _, v in side]:
        raise ValueError(f"packet timing, position, ownership, or side data changed: {props}, {side!r}")
    if summary["output"] != 2 or summary["refused"] or summary["input"] != summary["buffers_released"]:
        raise ValueError(f"initial packet or replay lost: {summary}")
    return trace, data, summary


def isolated(builds, samples, tmp):
    clients = [compile_client(b, HERE / "client.c", tmp / (str(i) + "-client"), flags=("-std=c17",))
               for i, b in enumerate(builds)]
    raw = nals((samples / (DELTA + ".bit")).read_bytes())
    params = [next(n for n in raw if kind(n) == t) for t in (32, 33, 34)]
    header = tmp / "params"
    header.write_bytes(annexb(params))
    user = bytes([5, 16]) + bytes(range(16)) + bytes([128])
    prefix, suffix = synthetic(39, user), synthetic(40, user)
    eos, eob = synthetic(36), synthetic(37)
    filler, aud = synthetic(38, bytes.fromhex("ffff80")), synthetic(35, bytes([0x50]))
    no_picture = {"VPS": params[:1], "SPS": params[1:2], "PPS": params[2:], "sets": params,
                  "prefix SEI": [prefix], "suffix SEI": [suffix], "filler": [filler], "EOS": [eos],
                  "EOB": [eob], "terminal": [eos, eob], "sets and prefix": [*params, prefix],
                  "suffix and terminal": [suffix, eos, eob], "mixed": [*params, prefix, suffix, filler, eos, eob],
                  "existing delimiter": [aud, filler], "reserved": [synthetic(42, bytes([128]))]}
    continuation = next(n for n in raw if kind(n) < 32 and not (n[2] & 0x80))
    no_new_aud = {**no_picture, "continuation slice": [continuation]}
    temporal = nals((samples / (TEMPORAL + ".bit")).read_bytes())
    ts_params = tmp / "ts-params"
    ts_params.write_bytes(annexb([next(n for n in temporal if kind(n) == t) for t in (32, 33, 34)]))
    pictures = {}
    for tid in (1, 2, 3, 4):
        picture = next(n for n in temporal if kind(n) < 32 and (n[1] & 7) == tid and n[2] & 0x80)
        pictures[f"picture TID+1={tid}"] = [prefix[:1] + bytes([tid]) + prefix[2:], picture, eos, eob]
    for label, units in {**no_new_aud, **pictures}.items():
        ps = ts_params if label in pictures else header
        path = tmp / "packet"
        path.write_bytes(annexb(units))
        reference = {}
        for mode in ("pass", "remove", "insert"):
            old, corrected, checked = [public_case(c, path, ps, mode, tmp / "trace") for c in clients]
            if corrected != checked or checked[1] is None:
                raise ValueError(f"corrected native and checked filters differ for {label}/{mode}")
            if mode != "insert" and old != checked:
                raise ValueError(f"{label}/{mode} changed")
            reference[mode] = checked[1]
            if mode == "insert" and label == "terminal" and old[1] is not None:
                raise ValueError("pinned original filter no longer reproduces terminal failure")
            if mode == "insert" and label == "sets" and (not old[1] or kind(nals(old[1])[0]) != 35):
                raise ValueError("pinned original no longer inserts a delimiter before isolated parameter sets")
        if label in no_new_aud:
            if reference["insert"] != reference["pass"]:
                raise ValueError(f"delimiter synthesized without a picture for {label}")
        else:
            typed = nals(reference["insert"])
            if (kind(typed[0]) != 35 or (typed[0][1] & 7) != (units[1][1] & 7)
                    or typed[1:] != nals(reference["pass"])):
                raise ValueError(f"inserted delimiter or following NALs differ for {label}")
    # Tail units belong to the preceding AU even when the packet also holds
    # the CRA and its parameter sets. Reserved/unspecified ranges have both
    # prefix and suffix classes in H.265 7.4.2.4.4.
    slice0 = next(n for n in raw if kind(n) < 32 and n[2] & 0x80)
    suffixes = [suffix, filler, *(synthetic(t, bytes([128])) for t in [45, 46, 47, *range(56, 64)]), eos, eob]
    for first in [*params, prefix, *(synthetic(t, bytes([128])) for t in [41, 44, 48, 55]), slice0]:
        next_au = [first, slice0] if first != slice0 else [slice0]
        path.write_bytes(annexb([*suffixes, *next_au]))
        control = public_case(clients[0], path, header, "pass", tmp / "trace")[1]
        corrected, checked = [public_case(c, path, header, "insert", tmp / "trace") for c in clients[1:]]
        if corrected != checked or checked[1] is None:
            raise ValueError("mixed-AU packet differs from corrected native")
        ordered = nals(checked[1])
        split = len(suffixes)
        if kind(ordered[split]) != 35 or ordered[:split] + ordered[split + 1:] != nals(control):
            raise ValueError("delimiter crossed the preceding picture's suffix")
        path.write_bytes(checked[1])
        for mode, expected in (("insert", checked[1]), ("remove", control)):
            a, b = [public_case(c, path, header, mode, tmp / "trace") for c in clients[1:]]
            if a != b or b[1] != expected:
                raise ValueError(f"{mode} did not find the existing delimiter after the previous AU")
    print("nine AU prefix/first-slice cases after 15 suffix NALs each: insertion, reinsertion and removal match")
    # Annex F permits enhancement-layer parameter sets to start an AU.
    multi = nals((samples / "MVHEVCS_A.bit").read_bytes())
    def layer(unit):
        return ((unit[0] & 1) << 5) | (unit[1] >> 3)
    first_picture = next(i for i, n in enumerate(multi) if kind(n) < 32)
    multi_sets = [next(n for n in multi if kind(n) == t and layer(n) == l)
                  for t, l in ((32, 0), (33, 0), (34, 0), (33, 1), (34, 1))]
    ps = tmp / "mv-params"
    ps.write_bytes(annexb(multi_sets))
    enhancement = [n for n in multi_sets if layer(n)]
    if [kind(n) for n in enhancement] != [33, 34]:
        raise ValueError("missing multilayer SPS/PPS fixture")
    path.write_bytes(annexb([eos, *enhancement, multi[first_picture]]))
    new = [public_case(c, path, ps, "insert", tmp / "trace") for c in clients[1:]]
    if new[0] != new[1] or [(kind(n), layer(n)) for n in nals(new[1][1])] != [
        (36, 0), (35, 0), (33, 1), (34, 1), (19, 0)
    ]:
        raise ValueError("the new AUD must precede the next picture's enhancement-layer prefixes")
    print("MVHEVCS_A: EOS, AUD, layer-1 SPS/PPS and base-layer IDR remain in order")
    path = tmp / "parameter-packet"
    path.write_bytes(annexb(params))
    edited = [public_case(clients[-1], path, header, mode + ":sample_aspect_ratio=4/3", tmp / "trace")[1]
              for mode in ("pass", "insert")]
    unedited = public_case(clients[-1], path, header, "pass", tmp / "trace")[1]
    if not edited[0] or edited[0] != edited[1] or edited[0] == unedited:
        raise ValueError("skipping the delimiter also skipped an SPS edit")
    print(f"{len(no_picture)} non-picture cases, one continuation and {len(pictures)} pictures across pass, remove and insert; packet properties and replay match")


def remux(build, source, mode):
    return subprocess.run([build / "ffmpeg", "-nostdin", "-v", "error", "-xerror", "-f", "hevc",
                           "-i", source, "-map", "0:v:0", "-c:v", "copy", "-bsf:v", "hevc_metadata=aud=" + mode,
                           "-f", "hevc", "pipe:1"], capture_output=True)


def packets(probe, path):
    raw = subprocess.check_output([probe, "-v", "quiet", "-f", "hevc", "-show_packets",
                                   "-show_entries", "packet=pts,dts,duration,pos,size", "-of", "json", path])
    return json.loads(raw)["packets"]


def decoded_fate(builds, name, rendered, samples, tmp):
    name = "hevc-conformance-" + name
    for i, build in enumerate(builds[1:]):
        run_dir = tmp / f"fate-{i}-{name}"
        reports = run_dir / "tests/data/fate"
        reports.mkdir(parents=True)
        command = shlex.join(["framecrc", "-flags", "output_corrupt", "-i", str(rendered)])
        subprocess.run([builds[0] / "src/tests/fate-run.sh", "fate-" + name, samples.parent, "", build, command],
                       cwd=run_dir, check=True)
        if (reports / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
            raise ValueError("decoded upstream FATE report missing")


def ordered_conformance(builds, samples, tmp):
    for name, ordinal in (("NoOutPrior_A_Qualcomm_1", 25), ("RAP_B_Bossen_1", 70)):
        source = samples / (name + ".bit")
        old, native, candidate = [remux(b, source, "insert") for b in builds]
        for run in (old, native, candidate):
            run.check_returncode()
        if old.stdout == candidate.stdout or candidate.stdout != native.stdout:
            raise ValueError(f"{name} does not reproduce the ordering correction")
        rendered = tmp / (name + ".hevc")
        rendered.write_bytes(candidate.stdout)
        before, after = [packets(builds[-1] / "ffprobe", path) for path in (source, rendered)]
        if len(before) != len(after):
            raise ValueError(f"{name} packet count changed")
        def units(row, wire):
            p, n = int(row["pos"]), int(row["size"])
            return [kind(x) for x in nals(wire[p:p+n])]
        original = units(before[ordinal], source.read_bytes())
        emitted = units(after[ordinal], candidate.stdout)
        if original != [36, 32, 33, 34, 21, 40] or emitted != [36, 35, *original[1:]]:
            raise ValueError(f"{name} packet {ordinal} has NAL order {original} -> {emitted}")
        twice = remux(builds[-1], rendered, "insert")
        twice.check_returncode()
        if twice.stdout != candidate.stdout:
            raise ValueError(f"{name} acquired a duplicate delimiter on its second edit")
        decoded_fate(builds, name, rendered, samples, tmp)
        print(f"{name}: packet {ordinal} retained EOS before AUD/CRA; {len(after)} packets, idempotence and official frames match")


def conformance(builds, samples, tmp):
    source = samples / (DELTA + ".bit")
    old, corrected, checked = [remux(b, source, "insert") for b in builds]
    plain = remux(builds[0], source, "pass")
    plain.check_returncode()
    corrected.check_returncode()
    checked.check_returncode()
    if old.returncode == 0 or b"nuh_temporal_id_plus1 out of range: 9" not in old.stderr:
        raise ValueError("original terminal error was not reproduced")
    if not (checked.stdout == corrected.stdout == plain.stdout):
        raise ValueError("rewritten DELTAQP stream differs")
    rendered = tmp / "edited.hevc"
    rendered.write_bytes(checked.stdout)
    original, edited = [packets(builds[-1] / "ffprobe", path) for path in (source, rendered)]

    def clock(record):
        return tuple(record.get(k) for k in ("pts", "dts", "duration"))

    if [clock(p) for p in edited] != [clock(p) for p in original] or len(original) != 97:
        raise ValueError("packet timing or count changed")
    a, b = original[-1], edited[-1]
    end = nals(source.read_bytes()[int(a["pos"]):])
    if ([kind(x) for x in end] != [36, 37] or nals(checked.stdout[int(b["pos"]):]) != end
            or old.stdout != checked.stdout[:int(b["pos"])]):
        raise ValueError("complete terminal EOS/EOB payloads or preceding packet bytes differ")
    decoded_fate(builds, DELTA, rendered, samples, tmp)
    print(f"{DELTA}: {len(edited)} packets, {len(checked.stdout)} bytes and official decoded frames match; "
          f"last input {a}, output {b}; original stopped at {len(old.stdout)} bytes")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "corrected_native", "checked", "samples"):
        p.add_argument(name, type=Path)
    a = p.parse_args()
    builds = [b.resolve() for b in (a.stock, a.corrected_native, a.checked)]
    with tempfile.TemporaryDirectory() as directory:
        isolated(builds, a.samples.resolve() / "hevc-conformance", Path(directory))
        conformance(builds, a.samples.resolve() / "hevc-conformance", Path(directory))
        ordered_conformance(builds, a.samples.resolve() / "hevc-conformance", Path(directory))
