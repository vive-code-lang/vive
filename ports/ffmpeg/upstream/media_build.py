"""Build one FFmpeg with all checked media callbacks, and a matching stock control."""

import argparse
from collections.abc import Mapping
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
ROOT = PORT.parents[1]
sys.path.insert(0, str(HERE))
from build import prepare
from source_overlay import apply_source_patch, source_paths
from flac_build import library as flac_library, REGISTERED as FLAC_DECODE_ROOTS
from flac_encode_build import library as flac_encoder_library, REGISTERED_ROOTS as FLAC_ENCODE_ROOTS
from h264_idct_build import NAMES as IDCT_NAMES, BLOCK_NAMES, library as idct_library
from h264_nal_build import NAMES as NAL_NAMES, library as nal_library
from h264_pred_build import ENTRIES as PRED_NAMES, library as pred_library
from ima_build import library as ima_library
from pcm24_build import library as pcm24_library
from png_build import ENTRIES as PNG_ENTRIES, library as png_library
from qoi_build import library as qoi_library
from qtrle_encode_build import library as qtrle_library
from volume_build import VOLUME_ROOTS, library as volume_library
from y4m_build import library as y4m_library
sys.path.insert(0, str(PORT))
from avfilter.settb.build import library as settb_library
from avfilter.testsrc.build import library as testsrc_colors_library
from reference import CACHE, REVISION, configure_args
from pcm.build import MAPS as PCM_MAPS, PACKED, PLANAR, library as linear_pcm_library
from pcm.codec.build import NAMES as PCM_CODEC_NAMES, library as pcm_codec_library
from pcm.special.build import DECODERS as SPECIAL_DECODERS, ENCODERS as SPECIAL_ENCODERS, ENTRIES as SPECIAL_ENTRIES, library as special_pcm_library
from pcm.disc.build import EXPORTS as DISC_ENTRIES, library as disc_pcm_library
from pcm.disc.framing.build import library as disc_framing_library
from pcm.s302m.build import library as s302m_library
from h264_entropy.build import archive as cavlc_archive
from h264_mc_chroma.native_build import NAMES as CHROMA_NAMES, library as chroma_library
from bsf.build import library as bsf_library
from swresample.build import library as swr_library, SWR_CALLERS, SWR_CONFIGURED_ROOTS, SWR_PATCHES
from transpose.build import library as transpose_library
from mpaudio.build import library as mpaudio_library, MPEG_REGISTERED_CALLERS, MPEG_CONFIGURED_ROOTS, MPEG_CALLER_CONDITIONS, MPEG_OPTIONAL_PATCHES
from ffv1.build import library as ffv1_library
from ffv1.rows.build import library as ffv1_rows_library
from fftools.build import library as fftools_library
from upstream.packages import add_native_options, discover_packages
from upstream.provider_delivery import declaration, qualify
from upstream.provider_install import install as install_providers

PACKAGES = discover_packages()

PATCHES = {"g711": "vive-g711", "qoi": "qoi", "ima": "ima", "y4m": "y4m", "flac": "flac",
           "volume": "volume", "pcm24": "pcm24", "nal": "h264_nal", "h264-idct": "h264_idct",
           "png": "png", "flac-encode": "flac_encode", "qtrle": "qtrle",
           "linear-pcm": "../pcm/linear-pcm", "pcm-codec": "../pcm/codec/ffmpeg", "h264-pred": "h264_pred", "h264-cavlc": "../h264_entropy/ffmpeg",
           "bsf": "../bsf/ffmpeg", "special-pcm": "../pcm/special/special-pcm",
           "disc-pcm": "../pcm/disc/disc-pcm", "swr": "../swresample/ffmpeg",
           "transpose": "../transpose/transpose", "mpaudio": "../mpaudio/registered",
           "disc-framing": "../pcm/disc/framing/disc-framing", "s302m": "../pcm/s302m/s302m", "ffv1-rice": "../ffv1/ffv1_rice",
           "ffv1-rows": "../ffv1/rows/ffv1_rows", "fftools": "../fftools/ffmpeg",
           "h264-mc-chroma": "../h264_mc_chroma/register", "settb": "../avfilter/settb/ffmpeg",
           "testsrc-colors": "../avfilter/testsrc/ffmpeg",
           **{package.feature: package.upstream_patch for package in PACKAGES}}
PATCH_BASE = {"disc-framing": "disc-pcm", "ffv1-rows": "ffv1-rice"}
NATIVE_PREREQUISITES = ("../srt/native-device-packet", "../srt/native-end-time", "../swscale/frame-backing")
CODEC_PATCHES = ("qtrle_encode",)
UPSTREAM_FIXES = ("checkasm-library-deps", "img2dec-local-close", "../avformat/packet/ffmpeg", "subtitle-decoder-header", "srt-readorder", "sami-readorder",
                  *SWR_PATCHES, *MPEG_OPTIONAL_PATCHES, *(fix for package in PACKAGES for fix in package.upstream_fixes))
# Objects with actual calls, used also to refresh dependencies on the external archives.
PCM_ENDIAN = "_l" if sys.byteorder == "little" else "_b"
DISC_CALLERS = ("pcm-dvd", "pcm-dvdenc", "pcm-bluray", "pcm-blurayenc")
DISC_FRAMING = (("dvd_header", "dvd_receive", "dvd_preserve"), ("dvd_config", "dvd_send"),
                ("bd_header",), ("bd_config", "bd_send"))
CALLERS = {"libavcodec/pcm": ("decode_alaw", "encode_alaw", "decode_mulaw", "encode_mulaw", "decode_s24be", "encode_s24be",
                              *PCM_MAPS, *PCM_CODEC_NAMES, *(x for x in SPECIAL_ENTRIES if x == "sga_decode_u8" or x.endswith(PCM_ENDIAN))),
           **{"libavcodec/" + unit: (entry, *framing) for unit, entry, framing in zip(DISC_CALLERS, DISC_ENTRIES, DISC_FRAMING)},
           "libavcodec/s302m": ("aes3_header", "aes3_unpack"), "libavcodec/s302menc": ("aes3_format", "aes3_pack", "aes3_packet_size"),
           "libavcodec/ffv1dec": ("ffv1_packet_rice_get", "ffv1_packet_line_get", "ffv1_range_predict", "ffv1_range_restore",
                                  "ffv1_packet_slice_count", "ffv1_packet_slice", "ffv1_slice_crc"),
           "libavcodec/ffv1enc": ("ffv1_rice_put", "ffv1_line_put", "ffv1_range_predict", "ffv1_range_difference", "ffv1_slice_seal"),
           "libavcodec/qoidec": ("qoi_header", "qoi_info", "qoi_decode_frame"),
           "libavcodec/qoienc": ("qoi_encode_frame",),
           "libavcodec/adpcm": (),
           "libavcodec/flacdec": FLAC_DECODE_ROOTS, "libavcodec/h2645_parse": NAL_NAMES,
           "libavcodec/h264dsp": (*IDCT_NAMES, *BLOCK_NAMES),
           "libavcodec/h264pred": PRED_NAMES, "libavcodec/h264_cavlc": ("h264_registered_coefficients",),
           "libavcodec/h264chroma": CHROMA_NAMES,
           "libavcodec/pngdec": PNG_ENTRIES, "libavcodec/flacenc": FLAC_ENCODE_ROOTS,
           "libavcodec/qtrle": ("qtrle_rgb24_pass", "qtrle_depth_pass"),
           "libavcodec/qtrleenc": ("qtrle_encode_sizes", "qtrle_encode", "qtrle_history_new", "qtrle_history_update", "qtrle_history_close"),
           "libavcodec/bsf/chomp": ("bsf_filter_chomp",), "libavcodec/bsf/dump_extradata": ("bsf_filter_dump",),
           "libavcodec/bsf/aac_adtstoasc": ("bsf_adts_plan", "bsf_filter_transform"),
           "libavcodec/bsf/dca_core": ("bsf_dts_core", "bsf_filter_transform"),
           "libavcodec/bsf/eac3_core": ("bsf_eac3_core", "bsf_filter_transform"),
           "libavcodec/bsf/movsub": ("bsf_filter_text2mov", "bsf_filter_mov2text"),
           "libavcodec/bsf/imx_dump_header": ("bsf_filter_imx",),
           "libavcodec/bsf": ("bsf_chomp", "bsf_prefix", "bsf_prepend", "bsf_movtext_slice", "bsf_textmov_write", "bsf_imx_write"),
           **MPEG_REGISTERED_CALLERS,
           "fftools/cmdutils": ("ff_cli_key", "ff_cli_split", "ff_cli_apply", "ff_cli_flat"),
           **SWR_CALLERS, "libavfilter/vf_transpose": ("transpose_slice",),
           "libavformat/yuv4mpegdec": ("y4m_select", "y4m_size", "y4m_packet", "y4m_seek"),
           "libavformat/yuv4mpegenc": ("y4m_size", "y4m_write_header", "y4m_write_frame", "y4m_plane", "y4m_range"),
           "libavfilter/af_volume": VOLUME_ROOTS,
           "libavfilter/settb": ("settb_config", "settb_activate"),
           "libavfilter/vsrc_testsrc": ("allrgb_row", "allyuv_row", "allrgb_init", "allrgb_config",
                                        "testsrc_activate", "allrgb_paint", "testsrc_uninit",
                                        "hald_side", "hald_paint", "hald_samples", "chart_dimensions", "chart_paint", "spectrum_row", "spectrum_paint", "bars_paint", "bar_fill",
                                        "zone_lut", "zone_slice", "zone_samples", "ramp_line", "ramp_paint",
                                        "classic_paint", "classic_row", "motion_noise", "motion_paint")}
BASE_CALLERS = dict(CALLERS)
for package in PACKAGES:
    for caller, roots in ((package.caller, package.roots), *package.additional_callers):
        CALLERS[caller] = (*CALLERS.get(caller, ()), *roots)
    for caller, _, _ in package.caller_features:
        CALLERS.setdefault(caller, ())


def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)


def source_patches():
    names = (*NATIVE_PREREQUISITES, *PATCHES.values(), *CODEC_PATCHES, *UPSTREAM_FIXES)
    return [HERE / (name + ".patch") for name in names]


def apply_patches(stock, src, out, *, features=None, patches=None):
    # Each option describes a change relative to stock configure or its named
    # prerequisite. Merge those changes without losing the other options.
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        directory = Path(tmp)
        base, merged = stock / "configure", directory / "combined"
        shutil.copyfile(base, merged)
        selected = PATCHES if features is None else features
        variants = dict(selected)
        for package in PACKAGES:
            if package.feature in selected:
                for path in package.configure_patches:
                    variants[path] = "../" + path.removesuffix(".patch")
        for feature, patch_name in variants.items():
            patch = HERE / (patch_name + ".patch")
            variant = directory / "configure"
            shutil.copyfile(base, variant)
            ancestor = base
            if feature in PATCH_BASE:
                prerequisite = HERE / (PATCHES[PATCH_BASE[feature]] + ".patch")
                run("git", "apply", "--include=configure", prerequisite, cwd=directory, env=env)
                ancestor = directory / "prerequisite"
                shutil.copyfile(variant, ancestor)
            run("git", "apply", "--include=configure", patch, cwd=directory, env=env)
            result = run("git", "merge-file", "-p", "--union", merged, ancestor, variant, stdout=subprocess.PIPE)
            merged.write_bytes(result.stdout)
        # A later patch can change the context of an earlier one. Rebuild
        # their shared files from stock even when resuming a partial build.
        patches = source_patches() if patches is None else patches
        paths = source_paths(patches, directory, env)
        for path in paths:
            (directory / path).parent.mkdir(parents=True, exist_ok=True)
            if (stock / path).is_file():
                shutil.copyfile(stock / path, directory / path)
        bases = {HERE / (PATCHES[name] + ".patch"): (HERE / (PATCHES[parent] + ".patch"),)
                 for name, parent in PATCH_BASE.items()}
        conflicts = []
        for patch in patches:
            try:
                apply_source_patch(stock, directory, patch, env, bases.get(patch, ()))
            except ValueError as failure:
                conflicts.append(str(failure))
        if conflicts:
            raise ValueError("FFmpeg provider patches do not compose:\n" + "\n".join(conflicts))
        for path in paths:
            if (directory / path).is_file():
                (src / path).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(directory / path, src / path)
            else:
                (src / path).unlink(missing_ok=True)
        shutil.copyfile(merged, src / "configure")


def configure_providers(configure, features, packages):
    """Link source-only command workers into the program that calls them."""
    programs = {}
    source_only = set()
    for package in packages:
        if package.program_library is not None:
            program, library = package.program_library
            programs.setdefault(program, []).append(library)
            source_only.add(package.feature)
    if programs:
        source = configure.read_text()
        anchor = 'for linkunit in $LIBRARY_LIST $PROGRAM_LIST'
        if anchor not in source:
            raise ValueError(f"{configure}: FFmpeg link dependency collection is missing")
        lines = []
        for name, libraries in programs.items():
            for library in libraries:
                lines.append(f'{library}_extralibs="-l{library}"')
                lines.append(f'append {name}_extralibs {library}_extralibs')
        configure.write_text(source.replace(anchor, "\n".join(lines) + "\n\n" + anchor, 1))
    return ["--enable-libvive-" + name for name in features if name not in source_only]


def libraries(out, compiler, cc, jobs=1, *, delivery="external"):
    generations = out / "native-libraries"
    generations.mkdir(exist_ok=True)
    link = Path(tempfile.mkdtemp(prefix="build-", dir=generations))
    standalone = link / "standalone"
    run(sys.executable, PORT / "build.py", "--audio-only", "--out", standalone, "--native-c", compiler, "--cc", cc)
    shutil.copyfile(standalone / "libvive_g711.a", link / "libvive_g711.a")
    for library in (qoi_library, ima_library, y4m_library, pcm24_library, linear_pcm_library, special_pcm_library,
                    nal_library, idct_library, pred_library, chroma_library, png_library, qtrle_library):
        library(link, compiler, cc)
    bsf_library(link, compiler, cc, ROOT / "core/runtime")
    mpaudio_library(link, compiler, cc, ffmpeg_source=out / "src-stock")
    pcm_codec_library(link, compiler, ROOT / "core/runtime", cc)
    disc_pcm_library(link, ROOT / "core", cc, native=compiler)
    disc_framing_library(link, ROOT / "core", cc, native=compiler)
    s302m_library(link, compiler, cc, ROOT / "core/runtime")
    ffv1_library(link, compiler, cc, ROOT / "core/runtime")
    ffv1_rows_library(link, compiler, cc, ROOT / "core/runtime")
    fftools_library(link, compiler, cc, ROOT / "core/runtime")
    settb_library(link, compiler, cc, ROOT / "core/runtime")
    testsrc_colors_library(link, compiler, cc, ROOT / "core/runtime")
    swr_library(link, compiler, ROOT / "core/runtime", cc)
    transpose_library(link, compiler, ROOT / "core/runtime", cc, PORT / "transpose/transpose.vive")
    cavlc_archive(compiler, ROOT / "core/runtime", cc, link)
    flac_library(link, compiler, cc, ROOT)
    flac_encoder_library(link, compiler, cc, ROOT, None)
    volume_library(link, compiler, cc, PORT / "volume.vive")
    install_providers(PACKAGES, PORT, link, compiler, cc, ROOT / "core/runtime", jobs, delivery=delivery)
    active = out / "link"
    if active.is_dir() and not active.is_symlink():
        active.rename(generations / ("prior-" + link.name))
    pointer = link / "active"
    pointer.symlink_to(os.path.relpath(link, out))
    os.replace(pointer, active)
    public_standalone = out / "standalone"
    if public_standalone.is_dir() and not public_standalone.is_symlink():
        public_standalone.rename(generations / ("standalone-" + link.name))
    if not public_standalone.is_symlink():
        public_standalone.symlink_to("link/standalone")
    return link


def symbols(target, mode, *, callers=None, patches=None, packages=None, manifest=None, local_evidence=None, jobs=1):
    found = {}
    added_units = set()
    if mode == "stock":
        patch_list = source_patches() if patches is None else patches
        summary = (run("git", "apply", "--summary", "--exclude=configure", *patch_list,
                       cwd=target, capture_output=True, text=True).stdout if patch_list else "")
        added_units = {line.split()[-1][:-2] for line in summary.splitlines()
                       if line.lstrip().startswith("create ") and line.endswith(".c")}
    config = {line for header in ("config.h", "config_components.h")
              for line in (target / header).read_text().splitlines()}
    def enabled_flag(flags):
        atoms = (flags,) if isinstance(flags, str) else flags
        return all((f"#define {name.removeprefix('!')} 1" in config) != name.startswith("!")
                   for name in atoms)

    conditions = {"fftools/ffplay": ["CONFIG_FFPLAY"]}
    for unit, flags in MPEG_CALLER_CONDITIONS.items():
        conditions.setdefault(unit, []).append(flags)
    configured = {"libavcodec/adpcm": [("!CONFIG_LIBVIVE_ADPCM_FAMILY", "decode_ima_wav_plane")]}
    providers = (manifest["providers"] if manifest is not None else
                 [declaration(p) for p in (PACKAGES if packages is None else packages)])
    for provider in providers:
        for unit, flags in provider["conditions"]:
            conditions.setdefault(unit, []).append(flags)
        for unit, flags, roots in provider["configured"]:
            configured.setdefault(unit, []).extend((flags, root) for root in roots)
    for unit, roots in (*SWR_CONFIGURED_ROOTS.items(), *MPEG_CONFIGURED_ROOTS.items()):
        configured.setdefault(unit, []).extend(roots)
    expected_by_unit = CALLERS
    if isinstance(callers, Mapping):
        expected_by_unit = callers
    elif manifest is not None:
        expected_by_unit = dict(BASE_CALLERS)
        for provider in providers:
            for unit, names in provider["callers"].items():
                expected_by_unit[unit] = (*expected_by_unit.get(unit, ()), *names)
            for unit, _, _ in provider["configured"]:
                expected_by_unit.setdefault(unit, ())
    expected = {}
    for unit in expected_by_unit if callers is None else callers:
        if unit in added_units or (unit in conditions and not any(map(enabled_flag, conditions[unit]))):
            continue
        roots = set(expected_by_unit[unit])
        roots.update(name for flag, name in configured.get(unit, ()) if enabled_flag(flag))
        expected[unit] = {"vive_" + root for root in roots} if mode == "vive" else set()
    local = qualify(target, expected, providers, jobs) if mode == "vive" else {}
    if local_evidence is not None:
        local_evidence.update(local)
    for unit, roots in expected.items():
        lines = subprocess.check_output(["nm", "-u", target / (unit + ".o")], text=True).splitlines()
        selected = {name for line in lines if line.split()
                    if (name := line.split()[-1].lstrip("_")).startswith("vive_")}
        wanted = roots - set(local[unit]["roots"]) if unit in local else roots
        if selected != wanted:
            raise RuntimeError(f"{unit}: found {sorted(selected)}, expected {sorted(wanted)} external roots")
        found[unit] = sorted(selected)
    return found


def registered(exe):
    inventory = {}
    for kind in ("decoders", "encoders", "demuxers", "muxers", "filters"):
        listing = subprocess.check_output([exe, "-hide_banner", "-" + kind], text=True)
        table = listing.split("--\n", 1)[1]
        inventory[kind] = sorted(line.split()[1] for line in table.splitlines() if line.strip())
    bsfs = subprocess.check_output([exe, "-hide_banner", "-bsfs"], text=True).split("Bitstream filters:\n", 1)[1]
    inventory["bsfs"] = sorted(line.strip() for line in bsfs.splitlines() if line.strip())
    protocols = subprocess.check_output([exe, "-hide_banner", "-protocols"], text=True)
    inputs, outputs = protocols.split("Input:\n", 1)[1].split("Output:\n")
    inventory["input_protocols"] = sorted(inputs.split())
    inventory["output_protocols"] = sorted(outputs.split())
    devices = subprocess.check_output([exe, "-hide_banner", "-devices"], text=True).split("---\n", 1)[1]
    rows = [(line[:3], line[3:].split()[0]) for line in devices.splitlines() if line.strip()]
    inventory["input_devices"] = sorted(name for flags, name in rows if "D" in flags)
    inventory["output_devices"] = sorted(name for flags, name in rows if "E" in flags)
    return inventory


def tool_registries(target):
    inventory = registered(target / "ffmpeg")
    tools = ["ffprobe"]
    if "#define CONFIG_FFPLAY 1" in (target / "config.h").read_text().splitlines():
        tools.append("ffplay")
    for tool in tools:
        listing = registered(target / tool)
        for kind, names in inventory.items():
            if names != listing[kind]:
                raise RuntimeError(f"{target}: ffmpeg and {tool} report different {kind}")
    return inventory


def build(args):
    out, archive = args.out.resolve(), args.archive.resolve()
    out.mkdir(parents=True, exist_ok=True)
    stock = out / "src-stock"
    prepare(stock, archive)
    if args.mode == "prepare":
        candidate = out / "src-vive"
        prepare(candidate, archive)
        apply_patches(stock, candidate, out)
        return {"ffmpeg_revision": REVISION, "vive_revision": args.vive_revision,
                "source": str(candidate), "composed_providers": list(PATCHES)}
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}
    if args.sdl_prefix:
        env["PKG_CONFIG_PATH"] = os.pathsep.join(filter(None, (
            str(args.sdl_prefix.resolve() / "lib/pkgconfig"), env.get("PKG_CONFIG_PATH"))))
    ffplay = args.ffplay
    if ffplay is None:
        pkg_config = shutil.which("pkg-config")
        ffplay = bool(args.sdl_prefix or pkg_config and subprocess.run(
            [pkg_config, "--exists", "sdl2 >= 2.0.1", "sdl2 < 3.0.0"], env=env).returncode == 0)
    programs = ["ffmpeg", "ffprobe", *(["ffplay"] if ffplay else [])]
    sdl_rpath = [f"-Wl,-rpath,{args.sdl_prefix.resolve() / 'lib'}"] if ffplay and args.sdl_prefix else []
    modes = ("stock", "vive") if args.mode == "both" else (args.mode,)
    receipt = {"ffmpeg_revision": REVISION, "vive_revision": args.vive_revision, "profile": args.profile, "system": platform.system(),
               "architecture": platform.machine(), "cc": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
               "builds": {}}
    for mode in modes:
        src, target = out / ("src-" + mode), out / mode
        prepare(src, archive)
        target.mkdir(exist_ok=True)
        flags = ["--disable-autodetect", "--disable-doc", "--disable-debug"]
        if args.profile == "checked":
            pcm_decoders = ",".join("pcm_" + codec for codec in (*PACKED, *PLANAR, *SPECIAL_DECODERS, "dvd", "bluray"))
            pcm_encoders = ",".join("pcm_" + codec for codec in (*PACKED, *PLANAR, *SPECIAL_ENCODERS, "dvd", "bluray"))
            pcm_wire = ",".join("pcm_" + codec for codec in PACKED)
            flags = [*configure_args(), "--enable-demuxer=h264,hevc,mov,image_png_pipe,apng", "--enable-muxer=mov,apng",
                     "--enable-decoder=" + pcm_decoders, "--enable-encoder=" + pcm_encoders,
                     "--enable-demuxer=" + pcm_wire, "--enable-muxer=" + pcm_wire,
                     "--enable-decoder=h264,hevc,png,apng,qtrle", "--enable-encoder=png,apng,qtrle,mp2,mp2fixed", "--enable-parser=h264,hevc,png",
                     "--enable-filter=asetnsamples,asplit,aperms,transpose,atrim,settb,asettb,allrgb,allyuv,xstack", "--enable-indev=lavfi",
                     "--enable-protocol=md5", "--enable-bsfs",
                     "--enable-demuxer=data,mp3,mpegts,matroska,srt", "--enable-muxer=data,mpegts,matroska",
                     "--enable-decoder=mp1,mp1float,mp2,mp2float,mp3,mp3float,mp3adu,mp3adufloat,mp3on4,mp3on4float,s302m,ffv1,movtext,srt,subrip",
                     "--enable-encoder=s302m,ffv1,movtext", "--enable-parser=mpegaudio"]
            if args.gpl:
                flags += ["--enable-decoder=ahx", "--enable-parser=ahx"]
            add_native_options(flags, PACKAGES)
        flags = [flag for flag in flags if flag not in ("--enable-ffplay", "--disable-ffplay")]
        flags += ["--enable-sdl2", "--enable-ffplay"] if ffplay else ["--disable-ffplay"]
        flags += [f"--cc={args.cc}", "--enable-version3", "--enable-zlib"]
        if args.gpl:
            flags.append("--enable-gpl")
        pkg_config = shutil.which("pkg-config")
        if pkg_config:
            dependencies = dict.fromkeys(dep for package in PACKAGES for dep in (
                *package.native_pkgconfig, *(package.native_gpl_pkgconfig if args.gpl else ()),
                *(package.stock_pkgconfig if mode == "stock" else ())))
            for flag, module in dependencies:
                if flag not in flags and subprocess.run([pkg_config, "--exists", module], env=env).returncode == 0:
                    flags.append(flag)
        ldflags = list(sdl_rpath)
        if mode == "vive":
            apply_patches(stock, src, out)
            link = libraries(out, args.native_c.resolve(), args.cc, args.jobs,
                             delivery=getattr(args, "provider_delivery", "external"))
            includes = [link / "provider-headers", link / "include", link, HERE, *(PORT / name for name in ("pcm", "pcm/codec", "pcm/special", "pcm/disc", "pcm/disc/framing", "pcm/s302m",
                        "h264_entropy", "h264_mc_chroma", "bsf", "swresample", "transpose", "ffv1", "ffv1/rows", "fftools")),
                        *(PORT / package.directory for package in PACKAGES)]
            flags += [*configure_providers(src / "configure", PATCHES, PACKAGES),
                      "--extra-cflags=" + " ".join("-I" + str(path) for path in includes)]
            ldflags.append(f"-L{link}")
        if ldflags:
            flags.append("--extra-ldflags=" + " ".join(ldflags))
        run(src / "configure", *flags, cwd=target, env=env)
        (target / "fftools/resources").mkdir(parents=True, exist_ok=True)
        run("make", f"-j{args.jobs}", *programs, cwd=target, env=env)
        registry = tool_registries(target)
        manifest = json.loads((link / "provider-delivery.json").read_text()) if mode == "vive" else None
        co_compiled = {}
        receipt["builds"][mode] = {**{name + "_bytes": (target / name).stat().st_size for name in programs},
            "programs": programs, "callback_imports": symbols(target, mode, manifest=manifest, local_evidence=co_compiled, jobs=args.jobs),
            "registered": {key: len(names) for key, names in registry.items()},
            "ffprobe_registered_names_match_ffmpeg": True}
        if mode == "vive":
            receipt["builds"][mode]["upstream_fixes"] = list(UPSTREAM_FIXES)
            receipt["builds"][mode]["provider_manifest"] = str(link / "provider-delivery.json")
            receipt["builds"][mode]["co_compiled"] = co_compiled
        if mode == "vive" and (out / "stock/ffmpeg").is_file():
            if registry != tool_registries(out / "stock"):
                raise RuntimeError("stock and substituted FFmpeg report different available components")
            receipt["registered_names_match_stock"] = True
    return receipt


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--provider-delivery", choices=("co-compiled", "external"), default="co-compiled",
                   help="compile eligible checked procedures with their FFmpeg caller, or use external archives")
    p.add_argument("--mode", choices=("stock", "vive", "both", "prepare"), default="both",
                   help="select the executable build, or compose the checked source without compiling")
    p.add_argument("--profile", choices=("checked", "builtin"), default="checked",
                   help="build just the acceptance dependencies, or the default built-in FFmpeg software components")
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--out", type=Path)
    p.add_argument("--native-c", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    p.add_argument("--ffplay", action=argparse.BooleanOptionalAction, default=None,
                   help="build and compare ffplay (default: when SDL2 is installed)")
    p.add_argument("--sdl-prefix", type=Path, help="use SDL2 installed under this prefix")
    p.add_argument("--gpl", action="store_true", help="also build FFmpeg components under its GPL option")
    p.add_argument("-j", "--jobs", type=int, default=min(os.cpu_count() or 1, 8))
    p.add_argument("--vive-revision", help="Git revision of the supplied checked media sources")
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    if args.out is None:
        args.out = CACHE / ("vive-media-suite" if args.profile == "checked" else "vive-media-builtin")
    report = build(args)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(args.out.resolve())
