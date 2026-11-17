# SPDX-License-Identifier: LGPL-2.1-or-later
"""Native-muxed audio, video and timed text, with WebVTT packet side data."""
import struct

from matroska.blocks.media import run


def mixed(stock, work):
    video = work / "input.yuv"
    audio = work / "input.s16"
    srt = work / "input.srt"
    vtt = work / "input.vtt"
    video.write_bytes(bytes((i * 13 + (i // 1152) * 23) % 256 for i in range(18 * 1152)))
    audio.write_bytes(b"".join(struct.pack("<h", (i * 171 % 65536) - 32768) for i in range(24000)))
    srt.write_text("1\n00:00:00,150 --> 00:00:00,950\nFirst subtitle\n\n"
                   "2\n00:00:01,250 --> 00:00:02,700\nA second line\ncontinues here\n")
    vtt.write_text("WEBVTT\n\nchapter-a\n00:00:00.300 --> 00:00:01.000 line:25% align:start\n"
                   "Caption one\n\nchapter-b\n00:00:01.600 --> 00:00:02.800 position:50%\nCaption two\n")
    args = [stock / "ffmpeg", "-v", "error", "-y", "-f", "rawvideo", "-video_size", "32x24",
            "-pixel_format", "yuv420p", "-framerate", "6", "-i", video, "-f", "s16le", "-ar", "8000",
            "-ac", "1", "-i", audio, "-i", srt, "-i", vtt, "-map", "0:v", "-map", "1:a",
            "-map", "2:s", "-map", "3:s", "-c:v", "ffv1", "-g", "4", "-c:a", "flac", "-c:s", "copy",
            "-fflags", "+bitexact", "-flags", "+bitexact", "-write_crc32", "0", "-cluster_time_limit", "400",
            "-f", "matroska"]
    file, pipe = work / "mixed-file.mkv", work / "mixed-pipe.mkv"
    run([*args, file])
    pipe.write_bytes(run([*args, "pipe:1"]))
    return file, pipe


def realaudio_288(damaged=False):
    """Interleave eight 38-byte RealAudio 28.8 frames into four Matroska Blocks."""
    from matroska.check import block, cluster, element, uint

    private = bytearray(46)
    struct.pack_into(">I", private, 24, 38)
    struct.pack_into(">HHH", private, 40, 4, 76, 38)
    header = element(0x1a45dfa3, element(0x4282, b"matroska"))
    info = element(0x1549a966, uint(0x2ad7b1, 1000000))
    audio = uint(0x9f, 1) + element(0xb5, struct.pack(">f", 8000))
    track = uint(0xd7, 1) + uint(0x73c5, 1) + uint(0x83, 2)
    track += element(0x86, b"A_REAL/28_8") + element(0x63a2, private) + element(0xe1, audio)
    frames = [bytes((n * 29 + i * 7) & 255 for i in range(38)) for n in range(8)]
    blocks = []
    for n in range(4):
        body = frames[n] + frames[n + 4]
        if damaged and n == 3:
            body = body[:-1]
        blocks.append(element(0xa3, block(1, n * 20, 0x80, body)))
    return header + element(0x18538067, info + element(0x1654ae6b, element(0xae, track)) +
                            cluster(b"".join(blocks), 0)), frames
