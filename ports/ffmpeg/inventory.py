"""Inventory the FFmpeg 8.1.1 source registries and the evidence for each Vive claim."""

import argparse
import json
import re
import subprocess
import sys
import tarfile
import tempfile
from collections import Counter
from pathlib import Path

PORT = Path(__file__).resolve().parent
sys.path.insert(0, str(PORT))
from reference import CACHE, RELEASE, REVISION


OUTPUT = PORT / "results/inventory.json"
GUIDE = OUTPUT.with_suffix(".md")
VIVE_BASE = "12901b65dbbec9f538a6241a95e7308892010818"

# FFmpeg configure obtains --list-* from these extern declarations.
REGISTRIES = {
    "decoders": ("libavcodec/allcodecs.c", "FFCodec", "decoder"),
    "encoders": ("libavcodec/allcodecs.c", "FFCodec", "encoder"),
    "hwaccels": ("libavcodec/hwaccels.h", "FFHWAccel", "hwaccel"),
    "demuxers": ("libavformat/allformats.c", "FFInputFormat", "demuxer"),
    "muxers": ("libavformat/allformats.c", "FFOutputFormat", "muxer"),
    "filters": ("libavfilter/allfilters.c", "FFFilter", "filter"),
    "parsers": ("libavcodec/parsers.c", "FFCodecParser", "parser"),
    "bsfs": ("libavcodec/bitstream_filters.c", "FFBitStreamFilter", "bsf"),
    "protocols": ("libavformat/protocols.c", "URLProtocol", "protocol"),
    "indevs": ("libavdevice/alldevices.c", "FFInputFormat", "demuxer"),
    "outdevs": ("libavdevice/alldevices.c", "FFOutputFormat", "muxer"),
}

STATUS = {
    "source_owned": "The entire named component in this role is implemented in Vive and qualified. Independent public API, tool and equivalence gates still apply.",
    "partial_callback": "A registered upstream path calls a checked Vive payload, helper or supported profile. Remaining native work and fallback are described in its evidence.",
    "partial_standalone": "The Vive application implements a selected comparable profile. The upstream registration has no Vive replacement.",
    "foreign_dispatch": "A documented Vive command delegates this work to native FFmpeg or the host. Exercising it contributes no source-owned implementation.",
    "unported": "No evidenced Vive port or specifically attributed dispatch for this role in this review. A stock or hybrid binary may still provide it.",
}


def claim(status, roles, scope, source, evidence):
    return dict(status=status, roles={k: v.split() for k, v in roles.items()}, scope=scope,
                source=source.split(), evidence=evidence.split())


# Publication-backed, role-specific claims. Merely appearing in a configured binary
# or in a stock fixture generation command does not establish an implementation.
CLAIMS = {
    "g711": claim("partial_callback", {"decoders": "pcm_alaw pcm_mulaw", "encoders": "pcm_alaw pcm_mulaw"},
                  "Complete A-law and mu-law sample transforms in both directions. FFmpeg retains PCM registration, frames, channel alignment, scheduling and errors.",
                  "g711.vive upstream/vive-g711.patch", "upstream/README.md check.py"),
    "pcm24": claim("partial_callback", {"decoders": "pcm_s24be", "encoders": "pcm_s24be"},
                   "Complete packed S24BE/native S32 sample transforms. Endian adaptation, FFmpeg frame geometry and callback lifecycle remain native.",
                   "pcm24.vive upstream/pcm24.patch", "upstream/pcm24.md"),
    "qoi": claim("partial_callback", {"decoders": "qoi", "encoders": "qoi"},
                 "Complete QOI RGB/RGBA frame coding, header, six chunk types and end marker. The checked decoder applies stricter malformed-input rules. FFmpeg retains parser, AVFrame/AVPacket lifecycle and image containers.",
                 "qoi.vive upstream/qoi.patch", "upstream/QOI.md"),
    "ima": claim("partial_callback", {"decoders": "adpcm_ima_wav"},
                 "Four-bit mono/stereo block decoding. Other bit widths and the registered encoder remain native.",
                 "adpcm_ima.vive upstream/ima.patch", "upstream/ima.md"),
    "flac_decode": claim("partial_callback", {"decoders": "flac"},
                         "PCM16 mono/stereo full-frame decoding with bounded STREAMINFO. Other sample depths and layouts use native paths at this revision.",
                         "flac.vive upstream/flac.patch", "upstream/flac.md"),
    "flac_encode": claim("partial_callback", {"encoders": "flac"},
                         "Packed PCM16 mono/stereo frame encoding with default compression settings. Other settings, block policy, metadata and API lifecycle remain native.",
                         "flac_encode.vive upstream/flac_encode.patch", "upstream/flac_encode.md"),
    "qtrle": claim("partial_callback", {"decoders": "qtrle"},
                   "RGB24 rows in complete and delta frames. Other depths and the encoder remain native at this revision.",
                   "qtrle.vive upstream/qtrle.patch", "upstream/qtrle.md"),
    "png_scanlines": claim("partial_callback", {"decoders": "png apng"},
                           "Registered PNG/APNG scanline reconstruction. Upstream handles chunk parsing, inflation, color expansion and animation in this integration.",
                           "png.vive upstream/png.patch", "upstream/png.md"),
    "png_static": claim("partial_standalone", {"decoders": "png"},
                        "All 15 static PNG color/depth combinations, noninterlaced and Adam7 to dense RGBA8, with checked chunks/CRCs and zlib inflation. APNG animation, native 16-bit output, color management and ancillary metadata reporting remain outside the standalone reader.",
                        "png_file.vive png_file_raster.vive png_file_samples.vive", "png_file.md results/png/standalone/samples-macos.json"),
    "nal": claim("partial_callback", {"decoders": "h264 hevc", "parsers": "h264 hevc"},
                 "Shared NAL start-code, RBSP and bit-length helpers. The native parser and decoder call these helpers; frame parsing, syntax and reconstruction are not whole Vive components.",
                 "h264_nal.vive upstream/h264_nal.patch", "h264_nal.md"),
    "idct": claim("partial_callback", {"decoders": "h264"},
                  "Selected 8-bit little-endian 4x4 full/DC inverse-transform slots. Other transforms, motion prediction, entropy decoding and native optimized dispatch remain separate.",
                  "h264_idct.vive upstream/h264_idct.patch", "upstream/h264_idct.md"),
    "y4m": claim("partial_callback", {"demuxers": "yuv4mpegpipe", "muxers": "yuv4mpegpipe"},
                 "Progressive planar 4:2:0 with explicit dimensions/rate, rational timing and seek arithmetic. Native format access, frame/packet I/O and other subsampling/interlace profiles remain.",
                 "y4m.vive upstream/y4m.patch", "upstream/y4m.md"),
    "volume": claim("partial_callback", {"filters": "volume"},
                    "Selected fixed-point S16 volume sample scaling. Negotiation, expression evaluation, other sample formats and filter lifecycle remain upstream.",
                    "volume.vive upstream/volume.patch", "results/mac-volume-signed/correctness.json volume_check.py"),
    "wave": claim("partial_standalone", {"demuxers": "wav", "muxers": "wav"},
                  "Checked RIFF/WAVE input, PCM16/A-law/mu-law output and bounded streaming through the standalone command. Registered WAV components, other sample formats, RF64 and RIFX are not replaced.",
                  "wav.vive wav_mux.vive wav_stream.vive", "wav_stream.md"),
    "native_flac_files": claim("partial_standalone", {"demuxers": "flac", "muxers": "flac"},
                               "Standalone native FLAC file/pipe framing for the admitted PCM16 mono/stereo profile. Upstream FLAC container registrations remain native.",
                               "flac_framing.vive flac_output.vive", "flac_output.md flac_framing_check.py"),
    "hflip": claim("partial_standalone", {"filters": "hflip"},
                   "Checked RGB24/YUV420P rows in the linked Vive application. FFmpeg's general vf_hflip filter, pixel formats and graph API remain native.",
                   "hflip.vive", "results/transcode/hflip/README.md"),
    "matroska_probe": claim("partial_standalone", {"demuxers": "matroska"},
                            "Checked EBML packet probe for selected MPEG-4 Part 2 and PCM16 tracks, SimpleBlocks and BlockGroups. Whole-input processing, no lacing, seek, CRC verification or general codec/metadata coverage. The published two-stream application uses native libavformat independently of this probe.",
                            "matroska/ebml.vive matroska/header.vive matroska/packet.vive", "matroska/README.md matroska/results.json"),
    "mpeg4": claim("foreign_dispatch", {"decoders": "mpeg4", "encoders": "mpeg4"},
                   "Vive schedules the two-stream pipeline. libavcodec performs MPEG-4 picture decode and encode.",
                   "recode/host.c encode/host.c transcode/host.c", "results/recode/av/README.md"),
    "container_dispatch": claim("foreign_dispatch", {"demuxers": "matroska mov image2", "muxers": "matroska"},
                                "The linked probe, decode, remux and recode profiles use upstream libavformat to inspect inputs or write Matroska. Checked packet scheduling and the image2 ownership fix do not implement these registrations.",
                                "packet_probe/host.c remux/host.c media_io.c recode/host.c", "packet_probe/README.md remux/README.md transcode/README.md"),
    "protocol_dispatch": claim("foreign_dispatch", {"protocols": "file fd pipe"},
                               "Selected commands open local files or pipes via native FFmpeg/OS adapters. No FFmpeg URLProtocol implementation was ported.",
                               "packet_probe/host.c media_io.c encode/host.c", "packet_probe/README.md remux/README.md"),
}

# Library ownership applies to the upstream public ABI, independently from
# helper algorithms which the standalone app may implement in checked source.
LIBRARY_SCOPE = {
    "avcodec": "Codec, parser and bitstream-filter APIs, packets, buffers, codec descriptors and HW acceleration. Selected callback payloads and checked application scheduling are recorded by role.",
    "avdevice": "Device registration, capture/playback, format/control messages and native platform APIs.",
    "avfilter": "Filter graphs, negotiation, scheduling, frames, buffer sources and sinks. The volume callback and standalone hflip row have separate entries.",
    "avformat": "Discovery, demux/mux, AVIO, protocols, metadata, timestamp and seek APIs. Selected formats and packet-owning application drivers are recorded separately.",
    "avutil": "Frames, buffers, allocation, dictionaries, rational/timestamp helpers, formats, channel layouts, hardware devices and common APIs. Standalone FLAC uses a checked MD5 implementation, not the avutil MD5 ABI.",
    "swresample": "Audio sample conversion, remix, resampling, timestamps, delay and option handling.",
    "swscale": "Pixel conversion, resizing, colorspace/range coefficients, filtering and native CPU dispatch. A checked limited-range application profile does not replace the public scaler.",
}
TOOLS = {
    "ffmpeg": ("partial_standalone", "C option parsing and file I/O plus checked codec, filter and selected remux/decode/encode/recode paths. FFmpeg's general options, filter graphs, scheduler and formats remain native.", "README.md"),
    "ffprobe": ("partial_standalone", "Selected packet listing and JSON fields using checked ownership and native libavformat discovery. Other writers, sections, frame/stream queries and options remain native.", "packet_probe/README.md"),
    "ffplay": ("unported", "No admitted Vive player, sync loop, event handling or renderer.", None),
}


def shell_words(text, name):
    match = re.search(rf'^{name}="([^"]*)"', text, re.MULTILINE)
    if not match:
        raise ValueError(f"missing configure list {name}")
    words = []
    for word in match[1].split():
        words.extend(shell_words(text, word[1:]) if word.startswith("$") else [word])
    return words


def declarations(text, kind, suffix):
    if kind == "FFFilter":
        return re.findall(r"^extern const FFFilter ff_[avfsinkrc]{2,5}_(\w+);", text, re.MULTILINE)
    return re.findall(rf"^[^#\n]*?extern[^\n]*?\b{kind} +ff_(\w+)_{suffix};", text, re.MULTILINE)


def registry_rows(source, configure, work):
    families = sorted(shell_words(configure, "COMPONENT_LIST"))
    if families != sorted(REGISTRIES):
        raise ValueError(f"upstream component families changed: {families}")
    rows = []
    for family, (path, kind, suffix) in REGISTRIES.items():
        listed = subprocess.check_output([source/"configure", "--list-"+family], cwd=work, text=True).split()
        names = sorted(set(listed))
        explicit = declarations((source/path).read_text(), kind, suffix)
        if set(explicit) != set(names) or len(listed) != len(names):
            raise ValueError(f"configure list and source declarations differ for {family}: {set(explicit)^set(names)}")
        selected = {}
        for label, profile in CLAIMS.items():
            for name in profile["roles"].get(family, []):
                if name not in names:
                    raise ValueError(f"{label}: unknown {family}/{name}")
                selected.setdefault(name, []).append(label)
        covered = {}
        for name, labels in sorted(selected.items()):
            # One upstream role may have both a checked probe and a foreign consumer.
            # Keep both evidence cards and count the strongest source ownership once.
            status = next(s for s in STATUS if any(CLAIMS[label]["status"] == s for label in labels))
            covered[name] = {"status": status, "evidence": labels}
        rest = [name for name in names if name not in covered]
        counts = Counter(record["status"] for record in covered.values())
        counts["unported"] = len(rest)
        rows.append(dict(family=family, declaration=path, upstream_registered=len(names),
                         by_status={k: counts[k] for k in STATUS}, covered=covered, unported_names=rest))
    return rows


def make_words(text, var):
    logical = text.replace("\\\n", " ")
    return [name for match in re.finditer(rf"^{re.escape(var)}\s*\+?=([^\n]*)", logical, re.MULTILINE)
            for name in match[1].split("#", 1)[0].split()]


def programs(source, configure):
    names = shell_words(configure, "PROGRAM_LIST")
    make = (source/"fftools/Makefile").read_text()
    files = {str(f.relative_to(source)) for f in (source/"fftools").rglob("*.c")}
    result = {}
    for name in names:
        status, scope, evidence = TOOLS[name]
        objects = [*make_words(make, f"OBJS-{name}"), *make_words(make, "OBJS-$(1)")]
        if "$(OBJS-resman)" in objects:
            objects += make_words((source/"fftools/resources/Makefile").read_text(), "OBJS-resman")
        units = {obj.replace("$(1)", name)[:-2]+".c" for obj in objects if obj.endswith(".o")}
        result[name] = dict(status=status, scope=scope, source_units=sorted(units & files), evidence=evidence)
    assigned = {unit for tool in result.values() for unit in tool["source_units"]}
    if set(names) != set(TOOLS) or files != assigned:
        raise ValueError(f"unassigned fftools sources: {files-assigned}")
    return result


def frontend_tables(source):
    common_path = "fftools/opt_common.h"
    pattern = r'\{\s*"([^"]+)"\s*,\s*OPT_TYPE_'
    common = set(re.findall(pattern, (source/common_path).read_text()))
    options = {}
    for name, file, declaration in (("ffmpeg", "ffmpeg_opt.c", "options"), ("ffplay", "ffplay.c", "options"),
                                    ("ffprobe", "ffprobe.c", "real_options")):
        path = "fftools/" + file
        body = array((source/path).read_text(), "const OptionDef " + declaration + "[] = {")
        if "CMDUTILS_COMMON_OPTIONS" not in body:
            raise ValueError(f"unexpected option declaration: {path}")
        specific = set(re.findall(pattern, body))
        options[name] = {"source": path, "count_with_common": len(specific | common),
                         "program_option_names": sorted(specific)}
    probe = (source/"fftools/ffprobe.c").read_text()
    body = array(probe, "static const AVTextFormatSection sections[] = {")
    # Sections can share display names; the enum keys distinguish those occurrences.
    sections = dict(re.findall(r'\[SECTION_ID_(\w+)\]\s*=\s*\{\s*SECTION_ID_\w+,\s*"([^"]+)"', body))
    formats = (source/"fftools/textformat/avtextformat.c").read_text()
    registered = array(formats, "static const AVTextFormatter *const registered_formatters[] =")
    writers = {}
    for symbol in re.findall(r'&(\w+)', registered):
        for path in (source/"fftools/textformat").glob("tf_*.c"):
            found = re.search(rf'\b{symbol}\s*=\s*\{{\s*\.name\s*=\s*"([^"]+)"', path.read_text())
            if found:
                writers[found[1]] = str(path.relative_to(source))
                break
        else:
            raise ValueError(f"no writer definition for {symbol}")
    if len(sections) != body.count("[SECTION_ID_") or not writers:
        raise ValueError("incomplete ffprobe section/formatter inventory")
    return {"common_option_source": common_path, "common_option_names": sorted(common),
            "options": options, "ffprobe_sections": sections, "text_formatters": dict(sorted(writers.items()))}


def libraries(source, configure):
    result = {}
    for name in shell_words(configure, "LIBRARY_LIST"):
        path = source / ("lib"+name)
        make = (path/"Makefile").read_text()
        headers = sorted(make_words(make, "HEADERS"))
        if not headers or not all((path/h).is_file() for h in headers):
            raise ValueError(f"missing public headers for {name}")
        result["lib"+name] = dict(scope=LIBRARY_SCOPE[name], public_abi="upstream",
                                  headers=headers, generated_headers=sorted(make_words(make, "BUILT_HEADERS")))
    return result


def array(text, declaration):
    return text.split(declaration, 1)[1].split("\n};", 1)[0]


def reference_tables(source, configure):
    # These public representations and support options do not share a codec/format denominator.
    def code(path):
        return (source/path).read_text()
    def table(path, names):
        if not names or len(names) != len(set(names)):
            raise ValueError(f"empty/duplicate upstream table in {path}")
        return {"source": path, "count": len(names), "names": sorted(names)}

    constants = re.search(r'for c in ([a-z_ ]+); do\s*printf "    &ff_%s,', configure).group(1).split()
    defaults = []
    for symbol in constants:
        path = "libavfilter/buffersink.c" if "sink" in symbol else "libavfilter/buffersrc.c"
        defaults.append(re.search(rf'const FFFilter ff_{symbol} = \{{\s*\.p.name\s*=\s*"([^"]+)"', code(path))[1])

    desc = array(code("libavcodec/codec_desc.c"), "static const AVCodecDescriptor codec_descriptors[] = {")
    pixel = array(code("libavutil/pixdesc.c"), "static const AVPixFmtDescriptor av_pix_fmt_descriptors[AV_PIX_FMT_NB] = {")
    sample = array(code("libavutil/samplefmt.c"), "sample_fmt_info[AV_SAMPLE_FMT_NB] = {")
    channels = array(code("libavutil/channel_layout.c"), "channel_layout_map[] = {")
    return {
        "always_registered_filters": {**table("configure; libavfilter/buffersrc.c; libavfilter/buffersink.c", defaults), "status": "unported"},
        "hardware_device_types": table("libavutil/hwcontext.c", re.findall(r'\[AV_HWDEVICE_TYPE_\w+\]\s*=\s*"([^"]+)"', code("libavutil/hwcontext.c"))),
        "codec_descriptors": table("libavcodec/codec_desc.c", re.findall(r'\.name\s*=\s*"([^"]+)"', desc)),
        "pixel_formats": table("libavutil/pixdesc.c", re.findall(r'\.name\s*=\s*"([^"]+)"', pixel)),
        "sample_formats": table("libavutil/samplefmt.c", re.findall(r'\.name\s*=\s*"([^"]+)"', sample)),
        "standard_channel_layouts": table("libavutil/channel_layout.c", re.findall(r'\{\s*"([^"]+)"\s*,\s*AV_CHANNEL_LAYOUT_', channels)),
        "configure_subsystems": table("configure: SUBSYSTEM_LIST", shell_words(configure, "SUBSYSTEM_LIST")),
        "optional_external_libraries": table("configure: EXTERNAL_LIBRARY_LIST + EXTERNAL_AUTODETECT_LIBRARY_LIST",
                                            sorted(set(shell_words(configure, "EXTERNAL_LIBRARY_LIST") + shell_words(configure, "EXTERNAL_AUTODETECT_LIBRARY_LIST")))),
        "optional_hardware_libraries": table("configure: HWACCEL_LIBRARY_LIST + HWACCEL_AUTODETECT_LIBRARY_LIST",
                                            sorted(set(shell_words(configure, "HWACCEL_LIBRARY_LIST") + shell_words(configure, "HWACCEL_AUTODETECT_LIBRARY_LIST")))),
        "fate_make_fragments": table("tests/fate/*.mak", [p.name for p in (source/"tests/fate").glob("*.mak")]),
    }


def inventory(source, work):
    if (source/"RELEASE").read_text().strip() != RELEASE:
        raise ValueError(f"expected FFmpeg {RELEASE}")
    config = (source/"configure").read_text()
    files = set(subprocess.check_output(["git", "-C", PORT, "ls-tree", "-r", "--name-only", VIVE_BASE, "."],
                                        text=True).splitlines())
    for entry in CLAIMS.values():
        for path in entry["source"] + entry["evidence"]:
            if path not in files:
                raise ValueError(f"claim file absent from Vive {VIVE_BASE}: {path}")
    rows = registry_rows(source, config, work)
    extras = reference_tables(source, config)
    filters = next(r for r in rows if r["family"] == "filters")
    if set(extras["always_registered_filters"]["names"]) & (set(filters["covered"]) | set(filters["unported_names"])):
        raise ValueError("mandatory filters already counted in the configurable registry")
    totals = {k: sum(r["by_status"][k] for r in rows) for k in STATUS}
    return dict(upstream=REVISION, release=RELEASE, vive_coverage_revision=VIVE_BASE, classification=STATUS,
                counting="Each configurable (family, name) has exactly one status, the strongest evidenced in the order shown. All applicable evidence cards remain attached, including native dispatch in other commands. Unported names are the complement. Additional tables are separate denominators.",
                configure_registered=sum(r["upstream_registered"] for r in rows), configure_by_status=totals,
                rows=rows, claims=CLAIMS,
                complete_payload_claims=["g711", "pcm24", "qoi"],
                programs=programs(source, config), frontend_tables=frontend_tables(source),
                public_libraries=libraries(source, config),
                additional_tables=extras)


def upstream_source(args, temporary):
    if args.upstream:
        source = args.upstream.resolve()
        if (source/".git").exists():
            if subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip() != REVISION:
                raise ValueError(f"expected Git checkout {REVISION}")
            subprocess.run(["git", "-C", source, "diff", "--quiet", "HEAD", "--", "configure", "fftools", "libav*", "libsw*"], check=True)
        elif source.name != "FFmpeg-"+REVISION:
            raise ValueError("use a clean pinned Git checkout or the FFmpeg-<revision> source archive directory")
        return source
    archive = args.archive or CACHE/f"n{RELEASE}.tar.gz"
    with tarfile.open(archive) as tar:
        prefix = "FFmpeg-"+REVISION
        if any(m.name.split("/")[0] != prefix for m in tar.getmembers()):
            raise ValueError(f"unexpected archive root; expected {prefix}")
        tar.extractall(temporary, filter="data")
    return temporary/prefix


def updated_guide(report):
    begin, end = "<!-- inventory-summary -->", "<!-- /inventory-summary -->"
    before, middle = GUIDE.read_text().split(begin)
    _, after = middle.split(end)
    counts = report["configure_by_status"]
    lines = [
        f"At Vive `{report['vive_coverage_revision'][:8]}`, **{counts['source_owned']:,} of the {report['configure_registered']:,} configurable upstream registry entries have a complete source-owned port**. "
        f"Checked Vive code participates in {counts['partial_callback']:,} entries through a callback or shared helper. "
        f"{counts['partial_standalone']:,} more have a selected standalone implementation, {counts['foreign_dispatch']:,} have documented native dispatch only, "
        f"and {counts['unported']:,} have no evidenced implementation or specifically attributed dispatch in this review. "
        "Each name, its implementation evidence and the unported complement appear in the [machine-readable inventory](inventory.json). "
        f"[Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/tree/{REVISION})",
        "",
        "| Upstream role | Configurable names | Source-owned | Partial callback | Partial standalone | Foreign dispatch only | Unported |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for row in report["rows"]:
        cells = [row["family"], f"{row['upstream_registered']:,}", *(f"{row['by_status'][s]:,}" for s in STATUS)]
        lines.append("| " + " | ".join(cells) + " |")
    lines.append("| **Total** | " + " | ".join(f"**{n:,}**" for n in [report["configure_registered"], *counts.values()]) + " |")
    return before + begin + "\n\n" + "\n".join(lines) + "\n\n" + end + after


def main():
    p = argparse.ArgumentParser(description=__doc__)
    source = p.add_mutually_exclusive_group()
    source.add_argument("--upstream", type=Path, help="clean pinned source tree")
    source.add_argument("--archive", type=Path, help="pinned codeload tarball (default: reference.py cache)")
    output = p.add_mutually_exclusive_group()
    output.add_argument("--out", type=Path, help="write full JSON (default: stdout)")
    output.add_argument("--write", action="store_true", help="update the checked-in JSON and its guide's generated table")
    output.add_argument("--check", action="store_true", help="verify the checked-in JSON and generated guide table")
    output.add_argument("--component", metavar="FAMILY:NAME", help="print the classification and evidence for one registry name")
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        report = inventory(upstream_source(args, Path(tmp)), Path(tmp))
    if args.component:
        family, sep, name = args.component.partition(":")
        row = next((r for r in report["rows"] if r["family"] == family), None)
        if not sep or not row or (name not in row["covered"] and name not in row["unported_names"]):
            p.error(f"unknown configure component {args.component!r}")
        item = row["covered"].get(name, {"status": "unported", "evidence": []})
        print(json.dumps({"family": family, "name": name, "status": item["status"], "declaration": row["declaration"],
                          "evidence": {k: report["claims"][k] for k in item["evidence"]}}, indent=2))
        return
    body = json.dumps(report, indent=2) + "\n"
    if args.check:
        if OUTPUT.read_text() != body or GUIDE.read_text() != updated_guide(report):
            raise SystemExit("inventory differs; regenerate with --write")
        print(f"{report['configure_registered']} configure names in {len(report['rows'])} families match the inventory and guide.")
    elif args.write:
        guide = updated_guide(report)
        OUTPUT.write_text(body)
        GUIDE.write_text(guide)
    elif args.out:
        args.out.write_text(body)
    else:
        print(body, end="")


if __name__ == "__main__":
    main()
