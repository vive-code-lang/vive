"""Build vive-ffprobe using checked Core exports and the C standard library."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from native_exports import export_sources

CORE = HERE.parents[2] / "core"
EXPORTS = {
    HERE / "aiff.vive": ("probe_aiff_header", "probe_aiff_text", "probe_aiff_packet"),
    HERE / "avc.vive": ("probe_avc_info", "probe_avc_packet", "probe_avc_clock"),
    HERE / "flac.vive": ("probe_flac_info", "probe_flac_samples"),
    HERE / "chapters.vive": ("probe_segment_section", "probe_chapter_atom", "probe_chapter_end",
                             "probe_wave_chapter_section", "probe_wave_cue", "probe_wave_label"),
    HERE / "matroska.vive": ("probe_mkv_metadata", "probe_mkv_child", "probe_mkv_text", "probe_mkv_target", "probe_mkv_track_info", "probe_m4v_profile", "probe_m4v_vol"),
    HERE / "probe.vive": ("probe_format", "probe_wave_stream", "probe_wave_packet", "probe_mkv_clock", "probe_video_rate", "probe_audio_fill", "probe_rescale"),
    HERE.parent / "avutil/time/time.vive": ("av_rescale_rnd",),
    HERE / "options.vive": ("probe_options", "probe_entry_list", "probe_select_streams"),
    HERE / "formatter.vive": ("probe_json_token", "probe_xml_token", "probe_line_token"),
    HERE / "text.vive": ("probe_render_text", "probe_quote", "probe_named", "probe_dump_line"),
    HERE / "wave.vive": ("probe_wave_meta", "probe_wave_tag", "probe_wave_duration"),
    HERE.parent / "wav_container.vive": ("wav_ffmpeg_info", "wav_ffmpeg_pipe_info"),
    HERE.parent / "opus/packet.vive": ("opus_packet",),
    HERE.parent / "matroska/stream.vive": ("mkv_track_timing", "mkv_laced_frames", "mkv_lace_trim"),
    HERE.parent / "matroska/packet.vive": ("mkv_open", "mkv_open_prefix", "mkv_select", "mkv_track", "mkv_packet_detail", "mkv_m4v_picture"),
}


def build(out, native_c, sanitize=False):
    generated = export_sources(native_c, out, EXPORTS.items())
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"] if sanitize else []
    binary = out / "vive-ffprobe"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", *flags, "-I", CORE / "runtime",
                    HERE / "main.c", HERE / "read.c", HERE / "metadata.c", HERE / "writer.c", HERE.parent / "matroska/reader.c",
                    *generated, "-lm", "-o", binary], check=True)
    return binary


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--sanitize", action="store_true")
    a = p.parse_args()
    print(build(a.out, a.native_c, a.sanitize))
