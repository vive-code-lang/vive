"""Build the checked Vive media modules and the file/pipe host."""

import argparse
import os
from pathlib import Path
import subprocess
import sys


PORT = Path(__file__).resolve().parent
sys.path.insert(0, str(PORT))
from mjpeg.jpeg_target import jpeg_decoder_for_cc
from native_exports import export_sources

CORE = PORT.parents[1] / "core"
DEFAULT_OUT = CORE.parent / ".research-cache/ffmpeg/vive"
G711 = ("decode_mulaw", "decode_alaw", "encode_mulaw", "encode_alaw")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT)
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--native-providers", action="store_true",
                        help="link the dependency-free CRC32 provider for PNG and APNG")
    parser.add_argument("--single-export", action="store_true", help="check each procedure separately for a compiler comparison")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--audio-only", action="store_true")
    parser.add_argument("--ffmpeg-build", type=Path, help="link pinned FFmpeg libraries for video decoding, encoding and Matroska copy")
    parser.add_argument("--parallel-recode", action="store_true", help="run the checked MPEG-4 decoder and encoder on separate workers")
    parser.add_argument("--sanitize", action="store_true", help="instrument the checked program and host with ASan/UBSan")
    parser.add_argument("--transcode-test-hooks", action="store_true", help="enable native decoder lifetime and refusal probes")
    parser.add_argument("--remux-test-hooks", action="store_true", help="enable native muxer lifetime and refusal probes")
    parser.add_argument("--encode-test-hooks", action="store_true", help="enable native encoder lifetime and refusal probes")
    parser.add_argument("--recode-test-hooks", action="store_true", help="trace both codec stages and retained frame and packet backings")
    args = parser.parse_args()
    if args.ffmpeg_build and args.audio_only:
        parser.error("the FFmpeg-linked video command requires video support")
    if args.parallel_recode and not args.ffmpeg_build:
        parser.error("--parallel-recode requires --ffmpeg-build")
    if (args.transcode_test_hooks or args.remux_test_hooks or args.encode_test_hooks or args.recode_test_hooks) and not args.ffmpeg_build:
        parser.error("client test hooks require --ffmpeg-build")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    flags = ["-std=c11", "-O3", "-fPIC", "-I", str(CORE / "runtime")]
    if args.sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]

    native = args.native_c.resolve()
    batch = not args.single_export

    def export(module, entries, directory=PORT, *trusted_modules, procedures=None):
        module_path = directory / (module + ".vive")
        grants = [arg for trusted in trusted_modules for arg in ("--trust-foreign-module", trusted)]
        if args.native_providers:
            selected = CORE / "std/native/crc32.vive"
            grants.extend(["--use-module", CORE / "std/crc32.vive", selected,
                           "--trust-asm-module", selected])
        sources = export_sources(native, out, [(module_path, entries)], procedures=procedures,
                                 grants=grants, cwd=CORE, batch=batch)
        objects = []
        for source in sources:
            obj = source.with_suffix(".o")
            subprocess.run([args.cc, *flags, "-c", source, "-o", obj], check=True)
            objects.append(obj)
        return objects

    codecs = export("g711", G711)
    library = out / "libvive_g711.a"
    subprocess.run(["ar", "rcs", library, *codecs], check=True)
    formats = export("wav", ["wav_demux", "wav_format", "wav_format_layout"])
    standalone = PORT / "standalone"
    formats += export("format", ["ff_wave_source", "ff_audio_frame"], standalone)
    formats += export("stream", ["ff_audio_write"], standalone, standalone / "stream.vive")
    formats += export("wave", ["ff_audio_route", "ff_wave_open", "ff_wave_header",
                               "ff_wave_payload"], standalone)
    formats += export("options", ["ff_audio_options", "ff_cli_video"], standalone, standalone / "options.vive")
    formats += export("volume", ["volume_s16le"])
    formats += export("info", ["wav_info_next", "wav_info_header", "wav_info_encode"], PORT / "wave")
    formats += export("wav_mux", ["wav_header", "wav_header_bits", "wav_header_layout"])
    formats += export("wav_pcm", ["wav_pcm_convert"])
    formats += export("wav_stream", ["wav_stream_start", "wav_stream_chunk", "wav_stream_extent", "wav_stream_frames"])
    formats += export("wav_container", ["wav_demux_info", "wav_ffmpeg_info", "wav_ffmpeg_pipe_info", "wav_ffmpeg_audio_info",
                                       "wav_container_start", "wav_ds64_size", "wav_ds64", "wav_validate_table",
                                       "wav_table_done", "wav_stream_step", "wav_wire_audio", "wav_rifx_format", "wav_swap_pcm"])
    formats += export("wav_wide_mux", ["wav_rf64_header", "wav_ffmpeg_header", "wav_rifx_header", "wav_ffmpeg_pad"])
    formats += export("output", ["wav_cli_header"], PORT / "wave")
    from aiff.build import EXPORTS as AIFF_EXPORTS
    formats += export("mux", AIFF_EXPORTS, PORT / "aiff")
    from ogg.modules import MODULES as OGG_MODULES
    for module, entries in OGG_MODULES.items():
        formats += export(module, entries, PORT / "ogg")
    from mpaudio.fixed_build import EXPORTS as FIXED_MP3_EXPORTS
    from mpaudio.fixed_tablegen import emit_c, generator
    flags.append("-DVIVE_WITH_FIXED_MPA")
    for module, entries in FIXED_MP3_EXPORTS.items():
        formats += export(module, entries, PORT / "mpaudio")
    mp3_tables = out / "mp3_fixed_tables.c"
    emit_c(mp3_tables, generator(native, out / "tablegen"))
    formats += export("adpcm_ima", ["ima_wav_pcm_bytes", "decode_ima_wav_block"])
    formats += export("flac_framing", ["flac_stream_info", "flac_total_samples", "flac_channel_mask"])
    formats += export("flac", ["flac_frame"])
    formats += export("flac_stream", ["flac_stream_start", "flac_stream_block", "flac_stream_layout", "flac_stream_packet"])
    formats += export("flac_encode", ["flac_encode_frame", "flac_encode_frame_bits"])
    formats += export("flac_output", ["flac_output_header", "flac_output_pcm"])
    formats += export("md5", ["md5_init", "md5_update", "md5_final"], CORE / "std")
    formats += export("pcm24", ["decode_s24be", "encode_s24be"])
    host = [PORT / "main.c", PORT / "flac_output.c", PORT / "flac_stream.c", PORT / "wav_stream.c",
            PORT / "aiff/command.c", PORT / "aiff/stream.c", PORT / "ogg/command.c", PORT / "ogg/stream.c", PORT / "wave/info.c"]
    host += [PORT / "mpaudio/fixed_command.c", PORT / "mpaudio/command_args.c", PORT / "mpaudio/fixed.c",
             PORT / "mpaudio/spectrum.c", PORT / "mpaudio/stream.c", mp3_tables]
    libraries = [library]
    if not args.audio_only:
        input_object = out / "ff_cli_input.o"
        subprocess.run([args.cc, *flags, "-c", standalone / "input.c", "-o", input_object], check=True)
        io_objects = [input_object]
        if args.ffmpeg_build:
            io_objects += export("image_members", ["ff_image_sequence", "ff_image_members"],
                                 standalone, standalone / "image_members.vive")
        io_library = out / "libvive_media_io.a"
        subprocess.run(["ar", "rcs", io_library, *io_objects], check=True)
        libraries.append(io_library)
        from avi.build import EXPORTS as AVI_EXPORTS
        formats += export("index", AVI_EXPORTS, PORT / "avi")
        host += [PORT / "avi/command.c", PORT / "avi/reader.c", PORT / "avi/writer.c"]
        formats += export("stream", ["mkv_open", "mkv_select", "mkv_track", "mkv_packet", "mkv_laces",
                                     "mkv_m4v_copy", "mkv_data_copy", "mkv_head_need", "mkv_open_prefix", "mkv_block",
                                     "mkv_pick", "mkv_stream_plan", "mkv_stream_time", "mkv_stream_end",
                                     "mkv_m4v_views", "mkv_data_views", "mkv_track_delay", "mkv_laced_frames",
                                     "mkv_packet_detail", "mkv_block_detail", "mkv_lace_trim",
                                     "mkv_track_timing", "opus_packet"], PORT / "matroska")
        host += [PORT / "matroska/command.c", PORT / "matroska/reader.c", PORT / "matroska/stream_reader.c"]
        formats += export("pnm", ["pnm_info", "pnm_decode", "pnm_encode"], PORT / "pnm")
        formats += export("packet", ["pnm_packet", "pnm_packet_decode", "pnm_packet_tail",
                                     "pnm_packet_recover", "pnm_packet_cadence"], PORT / "pnm")
        host.append(PORT / "pnm/stream.c")
        formats += export("pam", ["pam_info", "pam_decode", "pam_encode"], PORT / "pam")
        _, jpeg_decoder = jpeg_decoder_for_cc(args.cc)
        formats += export("mjpeg", ["mjpeg_info", "mjpeg_decode"], PORT / "mjpeg", procedures={"mjpeg_decode": jpeg_decoder})
        formats += export("image", ["sws_image_lanes", "sws_row_bytes"], PORT / "swscale")
        formats += export("resize", ["sws_resize"], PORT / "swscale")
        host.extend([PORT / "swscale/image_buffer.c", PORT / "swscale/image_dispatch.c"])
        webp = PORT / "webp"
        formats += export("riff", ["webp_info", "webp_packet_size"], webp)
        formats += export("encode", ["webp_plan", "webp_encode"], webp)
        formats += export("entropy", ["webp_entropy_header", "webp_meta_count", "webp_pixels"], webp)
        formats += export("huffman", ["webp_bank_info", "webp_groups"], webp)
        formats += export("transforms", ["webp_transform_header", "webp_restore_color", "webp_restore_palette",
                                         "webp_expand", "webp_rgba"], webp)
        formats += export("predict", ["webp_restore_predict"], webp)
        formats += export("output", ["webp_frame_size", "webp_output_plan", "webp_output_pixels"], webp)
        formats += export("render", ["webp_pack"], webp)
        host += [webp / "decode.c", webp / "output.c", webp / "stream.c"]
        formats += export("qoi", ["qoi_header", "qoi_decode", "qoi_encode"])
        formats += export("png_file", ["png_file_header", "png_file_plan", "png_file_collect", "png_file_render"])
        formats += export("png_encode", ["png_encode_plan", "png_encode_prefix", "png_encode_pass",
                                        "png_encode_row", "png_encode_chunk"])
        host += [PORT / "png_file.c", PORT / "png_output.c"]
        apng = PORT / "apng"
        formats += export("parse", ["apng_info", "apng_plan", "apng_frame", "apng_copy_range"], apng)
        formats += export("extract", ["apng_static"], apng)
        formats += export("compose", ["apng_compose", "apng_reset", "apng_mode"], apng)
        formats += export("encode", ["apng_prefix", "apng_encode_control", "apng_encode_data"], apng)
        formats += export("probe_rate", ["apng_probe_rate"], apng)
        formats += export("options", ["apng_ratio", "apng_dimensions"], apng)
        formats += export("ascii", ["ascii_decimal"], CORE / "std")
        formats += export("cli", ["apng_pipe_count", "apng_pipe_fix", "apng_fraction", "apng_schedule",
                                 "apng_schedule_tail", "apng_mux_interval", "apng_raw_clock", "apng_packet_clock", "apng_frame_bytes",
                                 "apng_mux_header", "apng_mux_control", "apng_probe"], apng)
        host += [apng / "decode.c", apng / "encode.c", apng / "command.c"]
        libraries.append("-lz")
        formats += export("y4m", ["y4m_header", "y4m_frame", "y4m_size", "y4m_write_header", "y4m_write_frame"])
        host += [PORT / "image.c", PORT / "video_stream.c", "-DVIVE_WITH_VIDEO"]
    if args.ffmpeg_build:
        sys.path.insert(0, str(PORT / "upstream"))
        from avclient import client_link
        ffmpeg = args.ffmpeg_build.resolve()
        transcode = PORT / "transcode"
        remux = PORT / "remux"
        encode = PORT / "encode"
        recode = PORT / "recode"
        formats += export("driver", ["transcode"], transcode, transcode / "media.vive")
        formats += export("driver", ["remux"], remux, remux / "mux.vive")
        formats += export("driver", ["encode_mpeg4"], encode, encode / "codec.vive")
        grants = (transcode / "media.vive", encode / "codec.vive")
        if args.parallel_recode:
            formats += export("parallel", ["parallel_decode", "parallel_encode"], recode, *grants, recode / "parallel.vive")
            mkv = PORT / "mkv_mux"
            formats += export("header", ["mkv_header"], mkv)
            formats += export("tags", ["mkv_tags", "mkv_duration_tag"], mkv)
            formats += export("index", ["mkv_cue_point", "mkv_cues_prefix", "mkv_seekhead"], mkv)
            formats += export("policy", ["mkv_clock", "mkv_duration_hint", "mkv_cluster", "mkv_block_prefix",
                                         "mkv_segment_patch", "mkv_duration_patch"], mkv)
            formats += export("session", ["mkv_drain", "mkv_finish"], mkv, mkv / "session.vive")
            host += [recode / "parallel.c", recode / "pipe_reader.c", mkv / "adapter.c"]
            flags += ["-DVIVE_PARALLEL_RECODE", "-DVIVE_MKV_MUX", "-pthread"]
        else:
            formats += export("driver", ["recode_mpeg4"], recode, *grants)
        formats += export("range", ["range_luma", "range_chroma"], encode)
        formats += export("hflip", ["hflip_row"])
        formats += export("qoi", ["qoi_encode_frame"])
        flags += ["-DVIVE_WITH_TRANSCODE", "-DVIVE_WITH_HFLIP", "-DVIVE_WITH_QOI_PIPE", "-DVIVE_WITH_REMUX", "-DVIVE_WITH_ENCODE", "-DVIVE_WITH_RECODE", "-DVIVE_SWS_WITH_FFMPEG",
                  "-I", str(ffmpeg), "-I", str((ffmpeg / "src").resolve())]
        if args.transcode_test_hooks or args.recode_test_hooks:
            flags.append("-DVIVE_TRANSCODE_TESTS")
        if args.remux_test_hooks:
            flags.append("-DVIVE_REMUX_TESTS")
        if args.encode_test_hooks or args.recode_test_hooks:
            flags.append("-DVIVE_ENCODE_TESTS")
        if args.recode_test_hooks:
            flags.append("-DVIVE_RECODE_TESTS")
        host += [transcode / "command.c", transcode / "host.c", remux / "command.c", remux / "host.c"]
        host += [encode / "command.c", encode / "host.c"]
        host += [PORT / "mpaudio/command.c", PORT / "mpaudio/client.c"]
        flags.append("-DVIVE_WITH_MPA_CLIENT")
        host += [recode / "host.c", PORT / "media_io.c"]
        link = client_link(ffmpeg)
        link[0] = args.cc
        pos = link.index("ffprobe_g")
        link[pos:pos+1] = [out / "vive-ffmpeg", *flags, *host, *formats, *libraries]
        subprocess.run(link, cwd=ffmpeg, check=True)
    else:
        subprocess.run([args.cc, *flags, *host, *formats, *libraries, "-o", out / "vive-ffmpeg"], check=True)
    print(out / "vive-ffmpeg")


if __name__ == "__main__":
    main()
