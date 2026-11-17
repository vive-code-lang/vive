# libavutil timecode

`--enable-libvive-timecode` implements the public `av_timecode_*` functions
and the shared SMPTE unpacker in Surface. This covers NTSC drop-frame
adjustment, frame-number conversion, SMPTE 12M field marks, MPEG timecode,
text formatting, supported frame rates and initialization from text or
individual components. FFmpeg retains its public structs, pointers and log
callbacks. [Surface](timecode.vive) · [Upstream interface](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavutil/timecode.h)

Run `python3 ports/ffmpeg/avutil/timecode/check.py --stock STOCK --checked
CHECKED --stream VIDEO.hevc` with FFmpeg 8.1.1 builds supporting the HEVC
demuxer and MOV muxer. The public C client compares packed values, fields,
diagnostics, initialized structs and output buffers against stock. Cases
include negative frames, ten-minute drop-frame boundaries, 50 Hz field marks,
malformed BCD and text, nonstandard rates and integer overflow. The optional
elementary stream is remuxed with a drop-frame timecode. The check compares
both MOV files and their demuxed `tmcd` track metadata.
