"""Build pinned stock and optional checked Layer III FFmpeg executables."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0,str(ROOT))
from ports.ffmpeg.upstream.build import CACHE, prepare
from ports.ffmpeg.upstream.source_overlay import read, source_paths
from ports.ffmpeg.mpaudio.header.build import EVENT_HEADER, install_observer
from ports.ffmpeg.mpaudio.float.build import REGISTERED as FLOAT_DSP, append as add_float_dsp
from ports.ffmpeg.mpaudio.layers.build import objects as layer_objects
from ports.ffmpeg.mpaudio.external.lame import build as lame
from ports.ffmpeg.mpaudio.external.shine import build as shine
from ports.ffmpeg.mpaudio.external.twolame import build as twolame
from ports.ffmpeg.mpaudio.encoder.build import ENCODER, objects as encoder_objects
from ports.ffmpeg.mpaudio.parser.build import AHX as AHX_PARSER, PARSER, objects as parser_objects
from ports.ffmpeg.mpaudio.decoder.build import ENTRIES as DECODER, objects as decoder_objects
from ports.ffmpeg.mpaudio.entropy.build import ENTRY as ENTROPY, objects as entropy_objects
from ports.ffmpeg.mpaudio.demux.build import ENTRIES as DEMUX, objects as demux_objects
from ports.ffmpeg.mpaudio.rtp.build import ENTRIES as RTP, objects as rtp_objects
from ports.ffmpeg.mpaudio.mux.build import ENTRIES as MUX, objects as mux_objects
from ports.ffmpeg.mpaudio.history.build import ENTRIES as HISTORY, objects as history_objects
from ports.ffmpeg.mpaudio.synth_dsp.build import objects as synth_objects
from ports.ffmpeg.mpaudio.windows.build import objects as window_objects
from ports.ffmpeg.mpaudio.tables.build import objects as table_objects
from ports.ffmpeg.mpaudio.adu.build import ENTRIES as ADU, objects as adu_objects

OUT = CACHE/"mpaudio-registered/full-fixed"
COMMON = {
    "mpa_packet_regular": "packet/regular", "mpa_protected_crc": "crc", "mp3_side_fields": "side_info", "mp3_reorder": "spectral",
    "mp3_scalefactor_bits": "scalefactors", "mp3_scalefactors": "scalefactors",
    
    "mp3_scalefactors_padded": "scalefactors", "mp3_exponents": "exponents",
}
FIXED_DSP = {
    "mp3_antialias_fixed": "spectral", "mp3_requant_fixed": "requant",
    "mp3_stereo_fixed": "stereo", "mp3_imdct_fixed": "imdct", "mp3_synth_fixed": "synthesis",
}
HEADER = {"mpa_header_fields": "frame", "mpa_valid_header": "frame"}
EXPORTS = COMMON | FIXED_DSP | HEADER | {"mpa_trace_header": "header/observe", "mpa_alloc_select_kbps": "allocation", "mpa_header": "frame", "mp3_side_info": "side_info",
                                             "mp3_huff_try": "huffman_try", "mp3_huff_padded": "huffman_try"}

OPTIONAL_ENCODERS = (lame, shine, twolame)
MPEG_OPTIONAL_PATCHES = tuple(f"../mpaudio/external/{p.HERE.name}/registration" for p in OPTIONAL_ENCODERS)

LAYERS = ("mpa_layer_plan", "mpa_layer_samples", "mpa_layer_factors")
MPEG_REGISTERED_CALLERS = {
    **{f"libavcodec/{p.CODEC}": p.CALLERS for p in OPTIONAL_ENCODERS},
    "libavcodec/ahx_parser": AHX_PARSER,
    "libavcodec/mpegaudio": ("mpa_alloc_select_kbps",),
    "libavformat/mp3dec": DEMUX,
    "libavformat/mp3enc": MUX,
    "libavformat/rtpdec_mpa_robust": RTP,
    "libavcodec/mpegaudio_parser": PARSER,
    "libavcodec/mpegaudioenc": ENCODER,
    "libavcodec/mpegaudiodec_fixed": (*COMMON, *FIXED_DSP, *ADU, *LAYERS, *HISTORY, *DECODER, ENTROPY, "mpa_table_intensity"),
    "libavcodec/mpegaudiodec_float": (*COMMON, *FLOAT_DSP, *ADU, *LAYERS, *HISTORY, *DECODER, ENTROPY, "mpa_table_intensity"),
    "libavcodec/mpegaudiodec_common": ("mpa_table_common",),
    "libavcodec/mpegaudiodsp": ("mpa_windows_mdct",),
    "libavcodec/dct32_fixed": ("mp3_dct32_fixed",),
    "libavcodec/dct32_float": (),
    "libavcodec/mpegaudiodsp_fixed": ("mpa_windows_synthesis", "mpa_synth_filter_fixed", "mpa_window_fixed"),
    "libavcodec/mpegaudiodsp_float": ("mpa_windows_synthesis", "mpa_synth_filter_float"),
    "libavcodec/x86/mpegaudiodsp": ("mpa_windows_packed",),
    "libavcodec/mpegaudiodecheader": ("mpa_header_fields",),
    "libavformat/mov": (),
}
MPEG_CALLER_CONDITIONS = {
    "libavcodec/x86/mpegaudiodsp": "ARCH_X86",
    **{f"libavcodec/{p.CODEC}": f"CONFIG_{p.CODEC.upper()}_ENCODER" for p in OPTIONAL_ENCODERS},
    "libavcodec/ahx_parser": "CONFIG_AHX_PARSER",
    "libavformat/mp3enc": "CONFIG_MP3_MUXER",
    "libavformat/rtpdec_mpa_robust": "CONFIG_RTPDEC",
}
FLOAT_DCT = ("mp3_dct32_float", "mp3_dct32_host")
MPEG_CONFIGURED_ROOTS = {
    "libavformat/mov": (("!CONFIG_LIBVIVE_MOV", "mpa_valid_header"),),
    "libavcodec/dct32_float": tuple(("!HAVE_BIGENDIAN", name) for name in FLOAT_DCT),
    "libavcodec/mpegaudiodsp_float": (
        ("!HAVE_BIGENDIAN", "mp3_float_window"),
        ("!HAVE_BIGENDIAN", "mp3_float_window_host"),
        *((("ARCH_X86", isa, "!HAVE_BIGENDIAN"), name)
          for isa in ("HAVE_SSE2_EXTERNAL", "HAVE_AVX_EXTERNAL") for name in FLOAT_DCT),
    ),
    "libavcodec/mpegaudiodec_common": (("!CONFIG_HARDCODED_TABLES", "mpa_table_escape"),),
    "libavcodec/mpegaudiodec_fixed": (("!CONFIG_HARDCODED_TABLES", "mpa_table_small"),),
    "libavcodec/mpegaudiodec_float": (("!CONFIG_HARDCODED_TABLES", "mpa_table_small"),),
}


def library(out, native, cc, runtime=None, *, float_core=None, ffmpeg_source=None):
    runtime = runtime or ROOT/"core/runtime"
    inc = out/"include"
    inc.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE/"adapter_vive.h", inc/"vive_mpaudio.h")
    shutil.copyfile(HERE/"adapter.h", inc/"vive_mpaudio_adapter.h")
    shutil.copyfile(HERE/"header/api.h", inc/"vive_mpa_header_api.h")
    shutil.copyfile(HERE/"header/fields.h", inc/"vive_mpa_header_fields.h")
    shutil.copyfile(HERE/"packet/regular.h", inc/"vive_mpa_regular.h")
    install_observer(inc)
    objects = []
    for name, module in EXPORTS.items():
        source, obj = out/(name+".c"), out/(name+".o")
        program = HERE / (module + ".vive")
        grants = ["--trust-foreign-module", program] if module in ("packet/regular", "header/observe") else []
        with source.open("w") as dest:
            subprocess.run([native, "export", program, name, "vive_"+name, *grants],
                           cwd=ROOT/"core", stdout=dest, check=True)
        subprocess.run([cc,"-std=c11","-O3","-fPIC","-I",runtime,"-include",inc/"vive_mpaudio.h",
                        *EVENT_HEADER, "-c",source,"-o",obj],check=True)
        objects.append(obj)
    objects.extend(layer_objects(out, native, ROOT / "core", cc, runtime=runtime))
    objects.extend(table_objects(out, native, ROOT / "core", cc, runtime=runtime))
    objects.extend(encoder_objects(out, native, ROOT / "core", cc, runtime=runtime))
    objects.extend(parser_objects(out, native, ROOT / "core", cc, runtime=runtime))
    objects.extend(decoder_objects(out, native, cc, runtime))
    objects.extend(entropy_objects(out, native, cc, runtime))
    objects.extend(demux_objects(out, native, cc, runtime))
    objects.extend(mux_objects(out, native, cc, runtime))
    objects.extend(rtp_objects(out, native, cc, runtime))
    objects.extend(history_objects(out, native, cc, runtime))
    objects.extend(window_objects(out, native, cc, runtime))
    objects.extend(synth_objects(out, native, cc, runtime, ffmpeg_source=ffmpeg_source))
    objects.extend(adu_objects(out, native, cc, runtime))
    for encoder in OPTIONAL_ENCODERS:
        objects.extend(encoder.objects(out, native, cc, runtime))
    archive = out / "libvive_mpaudio.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    if float_core:
        add_float_dsp(out, float_core, cc, ffmpeg_source=ffmpeg_source)
    else:
        add_float_dsp(out, runtime.parent, cc, native=native, runtime=runtime, ffmpeg_source=ffmpeg_source)
    return archive


def install_registered(stock, target, patches, env):
    """Recompose managed source files when a registration changes between builds."""
    record = target.parent / "registered-sources"
    incoming = source_paths(patches, target.parent, env) | {"configure"}
    previous = set(record.read_text().splitlines()) if record.exists() else set()
    with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
        staging = Path(tmp)
        for name in incoming | previous:
            original = stock / name
            if original.exists():
                dest = staging / name
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(original, dest)
        subprocess.run(["git", "apply", *patches], cwd=staging, env=env, check=True)
        for name in incoming | previous:
            src, dest = staging / name, target / name
            if read(src) == read(dest):
                continue
            if src.exists():
                dest.parent.mkdir(parents=True, exist_ok=True)
                src.replace(dest)
            else:
                dest.unlink()
        manifest = staging / "registered-sources"
        manifest.write_text("".join(name + "\n" for name in sorted(incoming)))
        manifest.replace(record)


def build(out, mode, native, cc, archive, jobs, float_core=None, runtime=None, *, gpl=False, configure_args=()):
    out.mkdir(parents=True,exist_ok=True)
    src, target = out/("src-"+mode), out/mode
    if src.is_symlink() or target.is_symlink():
        raise ValueError(f"Choose an isolated output directory for {mode}")
    prepare(src,archive)
    target.mkdir(exist_ok=True)
    flags = ["--disable-everything","--disable-autodetect","--disable-doc","--disable-debug","--disable-ffplay",
             "--enable-ffmpeg","--enable-ffprobe","--enable-protocol=file,pipe","--enable-demuxer=mp3,wav,pcm_s16le,pcm_f32le",
             "--enable-muxer=mp2,mp3,pcm_s16le,pcm_f32le",
             "--enable-decoder=mp1,mp1float,mp2,mp2float,mp3,mp3float,mp3adu,mp3adufloat,mp3on4,mp3on4float,pcm_s16le,pcm_f32le",
             "--enable-encoder=mp2,mp2fixed,pcm_s16le,pcm_f32le","--enable-parser=mpegaudio","--enable-filter=atrim,aresample,aformat,anull",
             "--cc="+cc]
    if gpl:
        flags += ["--enable-gpl", "--enable-version3", "--enable-decoder=ahx", "--enable-parser=ahx", "--enable-demuxer=adx"]
    env = os.environ | {"GIT_CEILING_DIRECTORIES":str(out)}
    if mode == "vive":
        link = out/"link"
        stock = out / "src-stock"
        prepare(stock, archive)
        library(link, native, cc, runtime, float_core=float_core, ffmpeg_source=stock)
        patches = [HERE/"registered.patch", *(p.HERE/"registration.patch" for p in OPTIONAL_ENCODERS)]
        install_registered(stock, src, patches, env)
        flags += ["--enable-version3","--enable-libvive-mpaudio",f"--extra-cflags=-I{link/'include'}",
                  f"--extra-ldflags=-L{link}"]
    subprocess.run([src/"configure",*flags,*configure_args],cwd=target,env=env,check=True)
    subprocess.run(["make",f"-j{jobs}","ffmpeg","ffprobe"],cwd=target,env=env,check=True)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,default=OUT)
    p.add_argument("--archive",type=Path,default=CACHE/"n8.1.1.tar.gz")
    p.add_argument("--native-c",type=Path,default=ROOT/"core/.lake/build/bin/nativeC")
    p.add_argument("--runtime",type=Path,help="runtime headers for the fixed-point compiler")
    p.add_argument("--mode",choices=("stock","vive","both"),default="both")
    p.add_argument("--configure-arg", action="append", default=[], metavar="ARG",
                   help="pass an upstream FFmpeg configure option to both build profiles")
    p.add_argument("--float-core",type=Path, help="use a separate Core toolchain for binary32 DSP")
    p.add_argument("--gpl", action="store_true", help="also build CRI AHX in FFmpeg’s GPL comparison profile")
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("-j",type=int,default=8)
    args=p.parse_args()
    for mode in (("stock","vive") if args.mode=="both" else (args.mode,)):
        build(args.out.resolve(),mode,args.native_c.resolve(),args.cc,args.archive.resolve(),args.j,
              args.float_core.resolve() if args.float_core else None,
              args.runtime.resolve() if args.runtime else None, gpl=args.gpl, configure_args=args.configure_arg)
