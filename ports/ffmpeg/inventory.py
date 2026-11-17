"""Inventory the FFmpeg 8.1.1 source registries and the evidence for each Vive claim."""

import argparse
import json
import posixpath
import re
import subprocess
import sys
import tarfile
import tempfile
from collections import Counter
from pathlib import Path

PORT = Path(__file__).resolve().parent
sys.path.insert(0, str(PORT))
from inventory_coverage import current_claims
from reference import CACHE, RELEASE, REVISION


OUTPUT = PORT / "results/inventory.json"
GUIDE = OUTPUT.with_suffix(".md")
PORTING = PORT / "PORTING.md"
HISTORICAL_BASE = "127e50ccb34c74efd6cb1a29c4f5945ac1faf27b"
VIVE_BASE = "94d4da864ba10016b63108093d00daaaee185034"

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
    "partial_standalone": "A separate checked implementation covers a selected comparable profile through its own command or caller. This card does not establish a replacement in the upstream registration.",
    "registered_unqualified": "There is a checked implementation and a registered call site. This review has no matched, role-specific execution result for that registration.",
    "foreign_dispatch": "A documented Vive command delegates this work to native FFmpeg or the host. Exercising it contributes no source-owned implementation.",
    "unported": "No evidenced Vive port or specifically attributed dispatch for this role in this review. A stock or hybrid binary may still provide it.",
}


def claim(status, roles, scope, source, evidence, source_revisions=()):
    item = dict(status=status, roles={k: v.split() for k, v in roles.items()}, scope=scope,
                source=source.split(), evidence=evidence.split())
    if source_revisions:
        item["source_revisions"] = list(source_revisions)
    return item


# Publication-backed, role-specific claims. Merely appearing in a configured binary
# or in a stock fixture generation command does not establish an implementation.
LINEAR_PCM = ("pcm_s8 pcm_u8 pcm_s16le pcm_s16be pcm_u16le pcm_u16be pcm_s24le pcm_s24be "
              "pcm_u24le pcm_u24be pcm_s32le pcm_s32be pcm_u32le pcm_u32be pcm_s64le pcm_s64be "
              "pcm_f32le pcm_f32be pcm_f64le pcm_f64be pcm_s8_planar pcm_s16le_planar "
              "pcm_s16be_planar pcm_s24le_planar pcm_s32le_planar")

CLAIMS = {
    "linear_pcm": claim(
        "partial_callback", {"decoders": LINEAR_PCM, "encoders": LINEAR_PCM},
        "The registered 25 linear PCM decoders and 25 encoders convert packed/planar integer and "
        "floating-point sample lanes. The finite layout source shares the 21 maps. FFmpeg retains "
        "allocation, timing, channel layout and incomplete-packet policy. S24BE overlaps the separate pcm24 "
        "callback.",
        "pcm/linear.vive pcm/linear_pcm.h pcm/linear-pcm.patch",
        "pcm/README.md pcm/registered-fc5d5d53.json pcm/layout-results.json pcm/registry-framing.json",
        ("78e39b8cf104a94437d11b457ddf96b4c22c33b2", "f623f4497d45d55a3c31a6278440f2bcfba1f3be")),
    "special_pcm": claim(
        "partial_callback", {"decoders": "pcm_s24daud pcm_sga pcm_lxf pcm_vidc pcm_f16le pcm_f24le", "encoders": "pcm_s24daud pcm_vidc"},
        "Six registered sample decoders and the two upstream encoders for these formats. FFmpeg retains the "
        "PCM frame lifecycle, scalar configuration and incomplete-packet policy.",
        "pcm/special/samples.vive pcm/special/special-pcm.patch",
        "pcm/special/README.md pcm/special/registered.json pcm/registry-framing.json",
        ("fe65a594cb330ffb866fab804f98d5988d6fec8d",)),
    "disc_pcm": claim(
        "partial_callback", {"decoders": "pcm_dvd pcm_bluray", "encoders": "pcm_dvd pcm_bluray"},
        "DVD and Blu-ray sample packing, header interpretation and packet geometry in both directions, "
        "including the DVD carry plan. FFmpeg holds the carry buffer, admits formats and owns frames, "
        "packets and errors.",
        "pcm/disc/disc.vive pcm/disc/disc-pcm.patch pcm/disc/framing/framing.vive "
        "pcm/disc/framing/disc-framing.patch",
        "pcm/disc/results.json pcm/disc/framing/results.json pcm/registry-framing.json",
        ("787ee43ff3cae8da251738be437c771e3cc2c614", "90ceaf028f6b9cfeb7d9ec5e25a9fecc05f3f30e", "6d6c2f324837d1a9cf762e82eae13869716f520f")),
    "aes3": claim(
        "partial_callback", {"decoders": "s302m", "encoders": "s302m"},
        "SMPTE 302M header and 16/20/24-bit sample pairs, phase and non-PCM burst detection in software "
        "AVCodec. Embedded auxiliary codecs and MPEG-TS container handling remain upstream. This "
        "registration is outside the pcm_* prefix.",
        "pcm/s302m/aes3.vive pcm/s302m/s302m.patch",
        "pcm/s302m/README.md pcm/s302m/registered.json",
        ("758fb299002dcd6120154f520bf48bd32abaace2",)),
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
    "mpeg_audio": claim(
        "partial_callback", {"decoders": "mp3 mp3float"},
        "Ordinary Layer III header/side information and short-block spectral reordering in both software "
        "decoders, including signed Huffman symbols and scalefactor exponents. Scalar fixed-point decoding "
        "also uses checked antialias. Physically incomplete symbols can use the native reader. Reservoir "
        "switches, numeric requantization, stereo, IMDCT, synthesis and the registered parser stay upstream "
        "in this AVCodec profile. Layer I/II, ADU and MP3-on-4 use their native paths.",
        "mpaudio/frame.vive mpaudio/side_info.vive mpaudio/spectral.vive mpaudio/huffman_try.vive "
        "mpaudio/exponents.vive mpaudio/registered.patch",
        "mpaudio/registered.md mpaudio/registered-results.json mpaudio/registered-signed-results.json",
        ("78bab5fbbc8f24fb7b64ce4ca169014918df2c38", "05ab5151d91d6bbf00dd2b7eaf40cbf377d11bf1")),
    "mp3_fixed_command": claim(
        "partial_standalone", {"decoders": "mp3"},
        "Explicit fixed Layer III decoding to S16LE includes the reservoir, requantization, stereo, IMDCT, "
        "synthesis and gapless presentation. The full standalone application links no FFmpeg libraries. "
        "A midstream sample-rate change refuses after the published prefix. Other decoder selections or "
        "F32 output have separate linked-client behavior.",
        "mpaudio/fixed_frame.vive mpaudio/fixed_granule.vive mpaudio/imdct.vive mpaudio/synthesis.vive "
        "mpaudio/fixed_command.c", "mpaudio/fixed_command.md mpaudio/results/fixed-command-main.json",
        ("436f694d7a81475550267799c5d7b9d8a59e9ac5", "59b640f8dd55a92d9a7b48f2fa8b62acdf3a6376")),
    "mpeg_audio_packets": claim(
        "partial_standalone", {"demuxers": "mp3"},
        "A separate physical packet reader handles synchronized MPEG audio frames and ID3v1/v2 tags on files "
        "and pipes. It returns Xing/Info frames that stock removes from the logical packet stream. "
        "Free-format and unsynchronized input refuse. Its frame arithmetic does not replace the registered "
        "mpegaudio parser.",
        "mpaudio/frame.vive mpaudio/packet.vive mpaudio/stream.c",
        "mpaudio/README.md mpaudio/results/framing.json",
        ("78bab5fbbc8f24fb7b64ce4ca169014918df2c38",)),
    "ffv1_rice": claim(
        "partial_callback", {"decoders": "ffv1", "encoders": "ffv1"},
        "The registered software encoder and decoder use checked Rice rows for 1–19-bit symbols, "
        "range-row prediction and reconstruction, and slice footer/CRC processing. FFmpeg retains "
        "arithmetic-coder state, headers, plane traversal, remapping and frame allocation. Some damaged "
        "Rice packets refuse where stock emits incorrect pixels.",
        "ffv1/rice.vive ffv1/ffv1_rice.patch ffv1/rows/lines.vive ffv1/rows/range.vive ffv1/rows/footer.vive "
        "ffv1/rows/ffv1_rows.patch", "ffv1/README.md ffv1/results/registered.json ffv1/results/symbols.json "
        "ffv1/rows/README.md ffv1/rows/results/media.json",
        ("d5ac0561a794cdd249f60d8fb02ae23b6753873d", "9c72b9a9152d098600be1129dc2f74b61aa6968a")),
    "ffv1_gray": claim(
        "partial_standalone", {"encoders": "ffv1", "decoders": "ffv1"},
        "The standalone program encodes and decodes progressive v0 gray8 keyframes and deltas with the "
        "default quantization context and Rice entropy. The host supplies classic AVI I/O and buffers.",
        "ffv1/rows/gray.vive ffv1/rows/standalone.py", "ffv1/rows/README.md ffv1/rows/results/media.json",
        ("9c72b9a9152d098600be1129dc2f74b61aa6968a",)),
    "flac_decode": claim("partial_callback", {"decoders": "flac"},
                         "Checked full-frame decoding at 4–32 bits and 1–8 channels with a verified STREAMINFO size bound. Headerless input, unverified bounds and the legacy LPC option use stock. FFmpeg owns AVFrame allocation, layout and packet handling.",
                         "flac.vive upstream/flac.patch", "upstream/flac.md results/flac/registered-precision.json",
                                ("2ad3435a33a439c6e013b8b79aeb11885eda201a", "2f8d332009ae457b094675cda43407759880e8e2")),
    "flac_encode": claim("partial_callback", {"encoders": "flac"},
                         "The registered callback encodes negotiated 16/24/32-bit PCM at 1–8 channels with default compression settings. FFmpeg owns frame/packet lifetime, STREAMINFO and timestamps. Explicit compression levels and non-default predictor, Rice or LPC options use stock.",
                         "flac_encode.vive upstream/flac_encode.patch", "upstream/flac_encode.md results/flac-encode/registered-precision.json",
                                ("7e7c46303763c859cba6026c20976a887f6e5935", "0aec8de5700471b7412107a2adb6363bea7db862")),
    "qtrle": claim("partial_callback", {"decoders": "qtrle"},
                   "Registered decoder for key and delta packets at all eleven coded depths (1/2/4/8, 33/34/36/40 aliases, 16/24/32). FFmpeg retains AVFrame lifetimes, palette side data and codec/container dispatch.",
                   "qtrle.vive qtrle_depth.vive upstream/qtrle.patch", "upstream/qtrle.md results/qtrle/depths.json",
                                ("efe68163031e9824448b865e547e7e33afef8fb0",)),
    "qtrle_encode": claim(
        "partial_callback", {"encoders": "qtrle"},
        "Registered key/delta packet planning, emission and checked frame history for RGB24, RGB555BE, ARGB "
        "and GRAY8 in four-pixel units. FFmpeg owns AVFrame/packet publication. Arbitrary PAL8 input is "
        "unsupported.",
        "qtrle_encode.vive qtrle_encode_history.vive upstream/qtrle_encode.patch",
        "upstream/qtrle_encode.md results/qtrle/encode.json results/qtrle/encode-history.json results/qtrle/encode-history-media.json",
        ("e96e56d4d533fa1358e98219e130b341321a490c", "7e23cb8ce667cc2944ce3a773fc412f48ab29ab7")),
    "png_scanlines": claim(
        "partial_callback", {"decoders": "png apng"},
        "Checked scanline reconstruction in the registered PNG/APNG decoders, including a separately "
        "exercised Surface Paeth scalar. FFmpeg retains their chunk, inflation, color and animation "
        "machinery.",
        "png.vive upstream/png.patch surface/paeth.vive",
        "upstream/png.md surface/runtime.md surface/runtime-published.json"),
    "png_static": claim("partial_standalone", {"decoders": "png"},
                        "All 15 static PNG color/depth combinations, noninterlaced and Adam7 to dense RGBA8, with checked chunks/CRCs and zlib inflation. APNG animation, native 16-bit output, color management and ancillary metadata reporting remain outside the standalone reader.",
                        "png_file.vive png_file_raster.vive png_file_samples.vive", "png_file.md results/png/standalone/samples-macos.json",
                                ("12901b65dbbec9f538a6241a95e7308892010818", "247c8b19b7cf6ba35be41e1e3d5b2acc340dcf81")),
    "png_encode": claim(
        "partial_standalone", {"encoders": "png"},
        "The standalone encoder and image command accept ten raw formats and emit static noninterlaced/Adam7 "
        "PNG with fixed/mixed filters. The host streams rows and uses zlib for DEFLATE. Registered PNG "
        "encoding and ancillary metadata parity remain upstream.",
        "png_encode.vive png_encode_filter.vive png_output.c image.c",
        "png_encode.md results/png/standalone/png_encode-macos.json image_cli_check.py",
        ("0e31d4f771e94d3643f54139aa28f58759389602", "29ae3c2d30ebbf6a7bb439ab0b87cf4714353993")),
    "apng": claim(
        "partial_standalone", {"decoders": "apng", "encoders": "apng", "demuxers": "apng", "muxers": "apng"},
        "Checked animation framing, RGBA8 composition, timing and disposal, encoding and compressed packet "
        "copy in the image command. Staged input, full-canvas CLI re-encode, color/depth and "
        "finite/infinite-loop bounds are profile-specific. Registered PNG/APNG scanlines have separate "
        "callback evidence.",
        "apng/parse.vive apng/extract.vive apng/compose.vive apng/encode.vive apng/cli.vive",
        "apng/README.md apng/CLI.md apng/results-macos.json apng/cli-results-macos.json",
        ("b9148a4b296aa3801ae56e7ff6798848db6f6737", "f2377f0fffcd6201cfba55ddf28044db6e5e2e9c")),
    "netpbm": claim(
        "partial_standalone", {"decoders": "pbm pgm ppm pam", "encoders": "pbm pgm ppm pam"},
        "P1–P3 and raw P4–P6 decode, raw PBM/PGM/PPM encode, and P7 PAM encode/decode for admitted "
        "tuple/sample layouts. The standalone image command also splits P1–P6 packets and handles recovery. "
        "The wider PNM codec families and upstream registrations remain native.",
        "pnm/pnm.vive pnm/text.vive pam/pam.vive pnm/packet.vive image.c",
        "pnm/README.md pnm/results.json pnm/packet_results.json pam/README.md pam/results.json pam/cli.json",
        ("c54ad7932f8388649edc28f87ae2eeb8e469717c", "164b47f8ba97bf9f2a794c9f26e742a0da0d562c")),
    "netpbm_packets": claim(
        "partial_standalone", {"parsers": "pnm", "demuxers": "image2 image2pipe"},
        "The standalone input accepts a single named image2 file or concatenated P1–P6 images in image2pipe, "
        "including live-prefix delivery and bounded recovery. Packet bytes and samples were compared against "
        "FFmpeg’s registered PNM parser for PBM, PGM and PPM. Filename-pattern expansion, other image2 "
        "codecs and the parser's PFM-family inputs are outside this profile.",
        "pnm/packet.vive pnm/stream.c image.c",
        "pnm/packets.md pnm/packet_results.json pnm/geometry_results.json",
        ("164b47f8ba97bf9f2a794c9f26e742a0da0d562c", "1e75ebeb3a6c39d0c4f74cbc9387b4a5ba8d60f4")),
    "jpeg": claim(
        "partial_standalone", {"decoders": "mjpeg"},
        "Standalone Huffman SOF0 8-bit, SOF1/SOF2 8/12-bit, and SOF3 2–16-bit decoding, with default Huffman "
        "tables, lossless predictors, target-specific IDCT rounding and selected Adobe RGB/CMYK/YCCK "
        "layouts, including four-component and subsampled 12-bit alpha. Arithmetic coding, DNL and "
        "four-component 4:2:2 remain outside the profile. The "
        "registered MJPEG decoder is native.",
        "mjpeg/mjpeg.vive mjpeg/progressive.vive mjpeg/stock_idct.vive mjpeg/default_huffman.vive "
        "mjpeg/lossless.vive mjpeg/adobe.vive",
        "mjpeg/README.md mjpeg/results.json mjpeg/sequential-results.json mjpeg/7029723-macos.json "
        "mjpeg/linux/7029723.json mjpeg/adobe_check.py mjpeg/linux/ad82.json mjpeg/high-alpha-streams.json",
        ("6beeecfcb90e359a54efb5a029c78a6e26685b72", "844bc7e5c186ccf479129a75e58f02bb42404297", "9306c028def9d575bb249f8f45f8c03987346b05", "63db15b2ca62b1ca2eb50c0eba71784143a137da", "5e5a7045995288e79da2567178b31afa2bdd74a3")),
    "webp_lossless": claim(
        "partial_standalone", {"encoders": "libwebp", "muxers": "webp"},
        "The separate vive-webp command emits still VP8L and RIFF from RGBA8 or an explicitly supplied "
        "palette. Its comparable upstream still encoder is libwebp. Both FFmpeg and external libwebp decoded "
        "the output. The direct encoder preserves caller-supplied hidden RGB. Lossy encoding, animation "
        "and external encoder option parity remain open.",
        "webp/encode.vive webp/bits.vive webp/riff.vive",
        "webp/README.md webp/results-macos.json",
        ("60b1593b522b3b8275d1b8738973334eb02bc78e",)),
    "webp_stills": claim(
        "partial_standalone", {"decoders": "webp", "encoders": "libwebp libwebp_anim",
                              "demuxers": "image_webp_pipe image2 image2pipe", "parsers": "webp", "muxers": "webp"},
        "The independent application splits consecutive RIFF packets, decodes static VP8L to pixels, and "
        "encodes one lossless image under explicit libwebp or libwebp_anim selection. Its packet-size "
        "reader is comparable to the WebP parser on complete RIFF inputs. The stock registrations, "
        "incremental parser, lossy payloads and animation remain upstream. Transparent RGB and encoder "
        "choices differ on the recorded cases.",
        "webp/riff.vive webp/entropy.vive webp/huffman.vive webp/transforms.vive webp/stream.c webp/output.vive",
        "webp/README.md webp/decode-results-macos.json webp/cli-results-macos.json webp/options-results-macos.json",
        ("5a0085e3f0f4adb2f693ddac04614bb8a8d8ec5f",)),
    "nal": claim("partial_callback", {"decoders": "h264 hevc", "parsers": "h264 hevc"},
                 "Shared NAL start-code, RBSP and bit-length helpers. The native parser and decoder call these helpers; frame parsing, syntax and reconstruction are not whole Vive components.",
                 "h264_nal.vive upstream/h264_nal.patch", "h264_nal.md"),
    "idct": claim(
        "partial_callback", {"decoders": "h264"},
        "Twelve H.264 DSP slots for 4×4/8×8 residual add, DC/group selection, dequant and lossless add/clear "
        "at 8/9/10/12/14 bits on little-endian hosts. Intra prediction and CAVLC have separate evidence "
        "cards for this same decoder.",
        "h264_idct.vive h264_idct_blocks.vive upstream/h264_idct.patch",
        "upstream/h264_idct.md upstream/h264_idct_blocks_results.json",
        ("bd01da5f38a3a80228766e9cd4baabfb79b5a61e",)),
    "h264_prediction": claim(
        "partial_callback", {"decoders": "h264"},
        "52 H.264 intra-prediction function pointers, including 4×4/16×16 luma, filtered 8×8 luma, "
        "4:2:0/4:2:2 chroma and lossless predictor-add on little-endian hosts. Twenty streams exercised all "
        "65 supported size/mode combinations on arm64 and x86-64. Luma inter prediction, deblocking and decoder "
        "scheduling remain native.",
        "h264_pred.vive upstream/h264_pred.patch upstream/h264_pred_adapter.h",
        "upstream/h264_pred.md upstream/h264_pred_lossless_results.json upstream/h264_pred_lossless_f89.json",
        ("a3450f281dc4d3d6af05f7723dbfa68ba23f35e4", "aa71387e02945b96e03722c5195cac6fbb98bafa", "67e8a8a26e5c7ca92d057cc48ee171bac5a9032b", "188ec40946f4e6b2810e66eab5af884b1ef7efb6")),
    "h264_cavlc": claim(
        "partial_callback", {"decoders": "h264"},
        "Registered H.264 CAVLC residual syntax and checked coefficient scatter. FFmpeg owns macroblocks, "
        "neighboring counts, scan/quantizer selection, CABAC and picture storage. The checked residual "
        "refuses invalid data without a native retry.",
        "h264_entropy/cavlc.vive h264_entropy/bits.vive h264_entropy/scatter.vive h264_entropy/ffmpeg.patch",
        "h264_entropy/README.md h264_entropy/results.json",
        ("157a0d23002d859239394c0c15bccad5c279eb0f",)),
    "h264_inter_chroma": claim(
        "partial_callback", {"decoders": "h264"},
        "The registered software decoder installs six put/average chroma motion callbacks for widths "
        "2/4/8 at all 64 fractional phases and supported depths 8/9/10/12/14 on little-endian hosts. "
        "Luma and 4:4:4 quarter-pixel motion, reference management and scheduling remain native.",
        "h264_mc_chroma/chroma.vive h264_mc_chroma/register.patch",
        "h264_mc_chroma/README.md h264_mc_chroma/arm64.json h264_mc_chroma/x86_64.json",
        ("cfa4153f86f2a081fa1fc166d58515517a72cbe7",)),
    "y4m": claim("partial_callback", {"demuxers": "yuv4mpegpipe", "muxers": "yuv4mpegpipe"},
                 "Progressive planar 4:2:0 with explicit dimensions/rate, rational timing and seek arithmetic. Native format access, frame/packet I/O and other subsampling/interlace profiles remain.",
                 "y4m.vive upstream/y4m.patch", "upstream/y4m.md"),
    "volume": claim("partial_callback", {"filters": "volume"},
                    "Selected fixed-point S16 volume sample scaling. Negotiation, expression evaluation, other sample formats and filter lifecycle remain upstream.",
                    "volume.vive upstream/volume.patch", "results/mac-volume-signed/correctness.json volume_check.py"),
    "transpose": claim(
        "partial_callback", {"filters": "transpose"},
        "The registered CPU filter calls a checked transpose per plane/slice for all four directions and "
        "1/2/3/4/6/8/12/16-byte units. FFmpeg retains negotiation, passthrough, frames, threads and hardware "
        "filters. For eight wide formats, the candidate matched an independent oracle. Two stock examples "
        "crashed before producing pixels.",
        "transpose/transpose.vive transpose/transpose.patch transpose/transpose_frame.h",
        "transpose/README.md transpose/registered.json transpose/safety.json",
        ("536fbd2974fa9a665ce9719927873809a018ca87",)),
    "aresample": claim(
        "partial_callback", {"filters": "aresample"},
        "The registered aresample graph and public swr_convert reach the opt-in libswresample integer FIR "
        "and one-tap point paths. Other internal formats and the filter’s negotiation, conversion, remix and "
        "lifecycle remain upstream.",
        "swresample/ffmpeg.patch swresample/integer.vive swresample/point.vive swresample/clock.vive",
        "swresample/README.md swresample/results.json swresample/fate.json",
        ("90dfcb0f6df8130d6ada733b42342d25c68e95ac", "61e7f31c564f805df7f61fcddc3609752393b83e")),
    "wave": claim(
        "partial_standalone", {"demuxers": "wav", "muxers": "wav"},
        "Standalone RIFF/RF64/BW64/RIFX reader and RIFF/RF64/RIFX writers, including integer 8/16/24/32-bit "
        "PCM, admitted G.711, extensible layouts, physical packets, file/pipe behavior and RF64 "
        "auto/always/never policy. Exact wide-reader/CLI fallback differences and seekable fixups are "
        "recorded. The FFmpeg WAV registrations stay native.",
        "wav.vive wav_container.vive wav_wide_mux.vive wav_stream.vive wave/output.vive",
        "wav_stream.md wave/README.md wave/wide.md wave/results.json wave/wide_results.json "
        "wave/wide_sanitized.json",
        ("5146bb3302c94ae69131ad4bf9593313152466a0", "c0acf685c25e1c079137255b990dfc4b0a637b15")),
    "aiff": claim(
        "partial_standalone", {"demuxers": "aiff", "muxers": "aiff"},
        "Standalone AIFF/AIFF-C reading, writing and remux through vive-ffmpeg, one PCM stream, eight "
        "admitted representations, 1–8 channels, four text tags and physical packet delivery. Seekable "
        "finalization and finite or stock-style placeholder pipes are qualified. Compressed AIFF-C codecs "
        "and general FFmpeg AVFormat registrations remain native.",
        "aiff/container.vive aiff/mux.vive aiff/stream.c aiff/command.c",
        "aiff/README.md aiff/macos-qualification.json",
        ("f3faab246719a6698e98719080fc0b1707ba3acf", "3062ca80c59adc4797efcdf611dfd54b8af5db29")),
    "native_flac_files": claim(
        "partial_standalone", {"demuxers": "flac", "muxers": "flac"},
        "The standalone FLAC file/pipe reader scans physical subframes, emits complete frames on an open "
        "pipe, and enforces STREAMINFO bounds. The writer handles 8/16/24/32-bit PCM and 1–8 channels, "
        "patches metadata/MD5 on seekable files, and uses unknown counts on pipes. FFmpeg's native FLAC "
        "container registrations remain upstream.",
        "flac_framing.vive flac_stream.vive flac_stream.c flac_output.vive",
        "flac_output.md flac_stream.md results/flac/stream-packets.json results/flac/stream-reader.json "
        "results/flac/standalone-precision.json",
        ("c55172a735f46aacde22a2d0d148e27d33e54446", "808bd4dbe127f30bcbf9948d6f070ca0294dd327")),
    "hflip": claim("partial_standalone", {"filters": "hflip"},
                   "Checked RGB24/YUV420P rows in the linked Vive application. FFmpeg's general vf_hflip filter, pixel formats and graph API remain native.",
                   "hflip.vive", "results/transcode/hflip/README.md"),
    "ogg_flac": claim(
        "partial_standalone", {"demuxers": "ogg", "muxers": "ogg"},
        "The independent reader and writer implement Ogg pages, laces, granules, stream selection and "
        "interleaving for FLAC over files and pipes. Other logical codecs can be skipped. General Ogg "
        "codec mappings, seeking and FFmpeg's registered AVFormat implementations remain upstream.",
        "ogg/page.vive ogg/batch.vive ogg/flac.vive ogg/selection.vive ogg/stream.c",
        "ogg/README.md ogg/results.json ogg/sanitized.json ogg/cli-results.json ogg/cli-sanitized.json",
        ("6774884d170e9f41b247ea26eeabb48440ee3639", "1428b53e98260f101808a25ea192258b80c3bf61")),
    "opus_packet": claim(
        "partial_standalone", {"parsers": "opus"},
        "The checked container helper parses family-zero OpusHead and complete packet TOC, lengths, "
        "padding and duration. Duration is compared with the registered AVCodecParser with "
        "PARSER_FLAG_COMPLETE_FRAMES. Two malformed cases refuse where stock accepts. MPEG-TS framing, "
        "the registered parser and waveform coding remain upstream.",
        "opus/packet.vive", "opus/README.md opus/results.json matroska/opus-results.json",
        ("39d37b34cd7d84d91eefc50edeee2cff48fabf6f", "f5f7bb02fb27450bece69fd3ce3e3c57422727c2")),
    "avi": claim(
        "partial_standalone", {"demuxers": "avi", "muxers": "avi"},
        "The independent AVI CLI reads and writes RIFF/AVIX with FFV1, MJPEG or I420 video and integer "
        "PCM. Checked routines handle chunk geometry, stream clocks and classic/OpenDML index arithmetic. "
        "The host owns I/O and storage. General stream formats and native AVFormat registrations remain upstream.",
        "avi/riff.vive avi/index.vive avi/reader.c avi/writer.c avi/command.c",
        "avi/README.md avi/macos-qualification.json avi/macos-public.json",
        ("6026dac2b19fe0fdc0f434d86907b5203c670a94", "4f79ee1b686c29f5bfbf2a13415509b9c6682bbb")),
    "matroska_probe": claim(
        "partial_standalone", {"demuxers": "matroska"},
        "The standalone reader demuxes MPEG-4 Part 2, AVC, FFV1, PCM16, FLAC, AAC-LC and family-zero "
        "Opus, with physical packet boundaries, laces, timestamps, codec-private data and signed discard "
        "padding. Matroska and ffprobe share section traversal. Pipe-to-stdout publishes complete "
        "blocks before EOF. Mapped files and named destinations stage through validation. General seeks, "
        "CRCs, codecs and side data remain open. The linked A/V recoder still uses native input demuxing.",
        "matroska/ebml.vive matroska/header.vive matroska/packet.vive matroska/lace.vive "
        "matroska/codecs.vive matroska/aac_ffv1.vive matroska/stream.vive matroska/sections.vive opus/packet.vive",
        "matroska/README.md matroska/codec-results.json matroska/ffv1-aac-results.json "
        "matroska/stream-results.json matroska/all-tracks-results.json matroska/opus-results.json "
        "matroska/padding-results.json probe/codec-results.json",
        ("2dee19ea088b3fc496f2cda878835b5129e442c1", "11b830fd41457a5948498c91d901708100458698", "3132a91934b520e6e60fba5a34dc3df073726925", "f5f7bb02fb27450bece69fd3ce3e3c57422727c2", "2c7d3e72e36ddf48d86e2e73eba9bbdb70cf231a")),
    "matroska_mux": claim(
        "partial_standalone", {"muxers": "matroska"},
        "Checked Matroska writer in the two-stream A/V recoder for MPEG-4 Part 2 and mono 48-kHz PCM. It "
        "emits SimpleBlocks, tags, per-track durations and, on seekable output, SeekHead/Cues. The checked "
        "position procedure has a Lean certificate. Native AVIO and packet storage, the broader Matroska "
        "muxer and other track mixes remain upstream.",
        "mkv_mux/ebml.vive mkv_mux/header.vive mkv_mux/session.vive mkv_mux/block.vive mkv_mux/index.vive "
        "mkv_mux/position.vive",
        "mkv_mux/README.md mkv_mux/results.json mkv_mux/metadata-results.json mkv_mux/index-results.json "
        "mkv_mux/Position.lean",
        ("366724d4792044a436868e304b0c1813133cf1f5", "b91263eab2ac302400ffba1526d2cf1a4a6f7fdd", "304904961c76760c7c79b438c233695dea2b5970", "f2cad5baa7c08ce3c5b77d896b3bb9586fb8e7c2")),
    "matroska_dump_extra": claim(
        "partial_standalone", {"bsfs": "dump_extradata"},
        "The standalone Matroska copy command uses the checked BSF prefix logic for MPEG-4 VOP keyframes and "
        "all-packet mode. The configure name dump_extradata is exposed as dump_extra at runtime. Registered "
        "AVBSF evidence is separate.",
        "matroska/m4v.vive matroska/command.c bsf/packet.vive",
        "matroska/README.md matroska/copy-results.json bsf/results.json",
        ("57486fe32446f79800924858d181ee156fb688d7",)),
    "packet_bsfs": claim(
        "partial_callback", {"bsfs": "chomp dump_extradata"},
        "The real AVBSF callbacks trim trailing zero bytes or prepend codec extradata to key/all packets "
        "while suppressing duplicate prefixes. Vive checks packet custody, forwarding and cleanup around "
        "native allocation, property copying and reference-counted AVBuffer operations.",
        "bsf/packet.vive bsf/custody.vive bsf/ffmpeg.patch bsf/bsf_vive.h",
        "bsf/README.md bsf/results.json bsf/custody-results.json",
        ("5b4c763ef5a39c8f8a0c4d707be2f21f184d8081", "6f0b52d8ab260a21dee03891486743b9911a855d")),
    "mov_subtitles": claim(
        "partial_callback", {"bsfs": "text2movsub mov2textsub"},
        "Both registered filters use checked timed-text envelope lengths and packet custody. The decoder "
        "returns a bounded view of the original packet. The encoder owns a detached input through native "
        "destination allocation, property copying and release. FFmpeg still supplies AVBSF, allocation "
        "and reference primitives. This does not implement the MOV demuxer or subtitle codec.",
        "bsf/movsub.vive bsf/custody.vive bsf/ffmpeg.patch",
        "bsf/README.md bsf/movsub-results.json", ("e9344b768e9558168acc580b3589037b9497c057",)),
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
    "avcodec": "Codec, parser and bitstream-filter APIs, packets, buffers, descriptors and hardware acceleration. Named partial callbacks have separate evidence.",
    "avdevice": "Device registration, capture/playback, format/control messages and native platform APIs.",
    "avfilter": "Graph construction, negotiation, scheduling and frame ownership. Volume, transpose and the libswresample-backed aresample profile have separate callback entries. Hflip runs in the standalone application.",
    "avformat": "Format discovery, demux/mux, AVIO, protocols, metadata, timestamp and seek APIs. The registered Y4M callbacks and standalone container applications have separate entries.",
    "avutil": "Frames, buffers, dictionaries, timestamps, formats, channel layouts and hardware devices. Standalone checked timing and MD5 routines use their own entry points.",
    "swresample": "Audio format conversion, mixing, clocks and resampling. An opt-in stock-compatible context calls checked integer FIR and one-tap point kernels. FFmpeg owns the public ABI and surrounding context.",
    "swscale": "Pixel conversions, resampling, colorspace/range and CPU dispatch. A standalone positive-stride packed converter and resizer are qualified against stock. FFmpeg owns the public scaling ABI.",
}

LIBRARY_PROFILES = {
    "avutil": {
        "timestamps": {
            "status": "source_owned_functions", "revision": "f423c3678c6e6f9e4509649715a757d9f45a69ce",
            "upstream_functions": ["av_rescale_rnd", "av_rescale_q_rnd", "av_compare_ts", "av_add_stable", "av_rescale_delta"],
            "scope": "Independent vive_av_* exports compared with stock on individual values, repeated clock advances and real WAVE/Matroska probe clients. Checked Matroska laces use the shared rescaler. Upstream av_* symbols and the general libavutil ABI remain native.",
            "source": ["avutil/time/time.vive", "avutil/time/time_api.h", "matroska/lace.vive"],
            "evidence": ["avutil/time/README.md", "avutil/time/results.json", "avutil/time/chains.json",
                         "avutil/time/clients.json", "avutil/time/linux/ordinary.json"],
        },
        "flac_pcm_md5": {
            "status": "standalone_algorithm", "revision": "f7591df1232a04e94eb94de25213e3229f066441",
            "scope": "The seekable FLAC writer computes its PCM MD5 with checked Core procedures. This is an algorithm/caller comparison, not a replacement for FFmpeg's public AVMD5 state or symbols.",
            "source": ["../../core/std/md5.vive", "flac_output.c"],
            "evidence": ["../../core/bench/md5/README.md", "flac_output.md", "results/flac-encode/flac_output.json"],
        },
    },
    "swscale": {
        "packed_pixel_conversion": {
            "status": "partial_standalone", "revision": "a52772e66aeabd72a857d3fbbba4bd98c6363a1e",
            "scope": "17 same-size directions between RGBA and nine packed formats on full, positive-stride frames.",
            "source": ["swscale/image.vive", "swscale/packed.vive", "swscale/matrix.vive"],
            "evidence": ["swscale/README.md", "swscale/parity.json", "swscale/safety.json"],
        },
        "packed_resizing": {
            "status": "partial_standalone", "revision": "30384d5bf12a39e03c3e4d77fdfa5e255d46966e",
            "scope": "Point, bilinear and default bicubic in nine packed layouts with positive strides, including selected nearest RGB and packed gray horizontal downscales. The standalone Netpbm image command handles changing dimensions. General planar, tagged color, contextual sws_* ABI and the registered scale filter remain upstream.",
            "source": ["swscale/resize.vive", "swscale/gray_resize.vive", "swscale/rgb_resize.vive", "swscale/weights.vive"],
            "evidence": ["swscale/geometry.md", "swscale/geometry.json", "swscale/geometry-native.json",
                         "swscale/nearest.md", "swscale/nearest-pixels.json", "pnm/geometry_results.json",
                         "swscale/gray-horizontal/README.md"],
        },
    },
    "swresample": {
        "integer_fir_and_point": {
            "status": "partial_callback", "revision": "61e7f31c564f805df7f61fcddc3609752393b83e",
            "scope": "The opt-in library uses S16P/S32P FIR, interpolation and single-phase nearest samples at 16/32/64-bit internal widths. Both swr_convert and an actual aresample graph reach the kernels. Float FIR and the rest of the upstream public library remain native.",
            "source": ["swresample/integer.vive", "swresample/point.vive", "swresample/clock.vive", "swresample/ffmpeg.patch"],
            "evidence": ["swresample/README.md", "swresample/results.json", "swresample/fate.json"],
        },
    },
}

TOOLS = {
    "ffmpeg": ("partial_callback",
               "The opt-in ffmpeg groups arguments and applies option groups with checked Vive. FFmpeg owns "
               "the option tables, setters, graph and scheduler. The separate vive-ffmpeg runs selected image, "
               "audio, container, remux and recode commands.",
               ["fftools/results.json", "fftools/group-results-linux.json", "fftools/README.md", "README.md"]),
    "ffprobe": ("partial_standalone",
                "The independent probe reads selected WAVE, Matroska and AIFF inputs. It reports packets, "
                "streams, chapters, formats and errors, with JSON, default, compact, CSV, flat and INI "
                "writers. The registered tool has a checked flat argument walker. Native discovery, other "
                "inputs, fields and writers remain open.",
                ["probe/README.md", "probe/aiff-results.json", "probe/hierarchy-results.json", "probe/section-results.json", "fftools/flat_check.py"]),
    "ffplay": ("partial_callback",
               "The independent SDL2 player handles integer WAVE/FLAC audio or progressive 8-bit Y4M "
               "video, with checked clocks, seeking, pause and drain on the SDL dummy backends. Registered "
               "FFplay callback comparisons separately cover selected clock, read and presentation decisions. "
               "Full A/V synchronization, protocols and physical devices remain open.",
               ["play/README.md", "play/results/qualification.json", "play/results/sanitize.json",
                "../../benchmarks/studies/ffmpeg/reservation_products/filters/ffplay-callbacks/qualification-linux.json"]),
}


CURRENT_AVUTIL_PROFILES = {
    "rational": {
        "status": "partial_callback",
        "upstream_functions": ["av_reduce", "av_mul_q", "av_div_q", "av_add_q", "av_sub_q", "av_nearer_q",
                               "av_find_nearest_q_idx", "av_gcd_q", "av_q2intfloat", "av_d2q"],
        "scope": "Ten public functions on the tested ABI. The native adapter finds the array terminator, av_d2q retains a floating-environment fallback, and header-inline helpers remain upstream.",
        "source": ["avutil/rational/rational.vive", "avutil/rational/ffmpeg.patch"],
        "evidence": ["avutil/rational/linux-public.json", "avutil/rational/README.md"],
    },
    "backpointer_copy": {
        "status": "partial_callback", "upstream_functions": ["av_memcpy_backptr"],
        "scope": "Public API copy from overlapping output history. Both standalone memory checks and MSZH/G.723.1 decoders observed the implementation.",
        "source": ["avutil/backptr/backptr.vive", "avutil/backptr/ffmpeg.patch"],
        "evidence": ["avutil/backptr/README.md", "avutil/backptr/results/summary.json"],
    },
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


def registry_rows(source, configure, work, claims):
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
        for label, profile in claims.items():
            for name in profile["roles"].get(family, []):
                if name not in names:
                    raise ValueError(f"{label}: unknown {family}/{name}")
                selected.setdefault(name, []).append(label)
        covered = {}
        for name, labels in sorted(selected.items()):
            # One upstream role may have both a checked probe and a foreign consumer.
            # Keep both evidence cards and count the strongest source ownership once.
            status = next(s for s in STATUS if any(claims[label]["status"] == s for label in labels))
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
        profiles = LIBRARY_PROFILES.get(name, {})
        if name == "avutil":
            profiles = profiles | CURRENT_AVUTIL_PROFILES
        result["lib"+name] = dict(scope=LIBRARY_SCOPE[name], public_abi="upstream",
                                  headers=headers, generated_headers=sorted(make_words(make, "BUILT_HEADERS")),
                                  checked_profiles=profiles)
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


def pinned_receipt(path, revision=HISTORICAL_BASE):
    content = subprocess.check_output(["git", "-C", PORT, "show", f"{revision}:ports/ffmpeg/{path}"])
    return json.loads(content)


def fate_scope():
    mp3 = "mpaudio/registered-signed-results.json"
    ffv1 = "ffv1/rows/results/media.json"
    resample = "swresample/fate.json"
    audio = pinned_receipt(mp3)["fate"]
    video = pinned_receipt(ffv1)["fate"]
    conversion = pinned_receipt(resample)
    if audio["stock"] != audio["vive"] or video["stock"] != video["checked"]:
        raise ValueError("paired codec FATE targets differ")
    return {
        "full_suite": "unqualified",
        "scope": "Retained runs select applicable targets from their own configurations. No full matched FATE matrix, sample set or platform sweep has been qualified.",
        "examples_matched_targets": {mp3: len(audio["stock"]), ffv1: len(video["stock"]),
                                     resample: conversion["matched_targets"]},
    }


def binary_profiles():
    # Executable rosters establish availability at their own build revision.
    # Later feature-specific callback evidence lives in the individual cards.
    profiles = {}
    for name in ("checked", "builtin"):
        directory = "results/combined/1a6d1a5a"
        path = f"{directory}/{name}-build.json"
        media = f"{directory}/{name}-media.json"
        receipt = pinned_receipt(path)
        stock, candidate = (receipt["builds"][arm] for arm in ("stock", "vive"))
        if (receipt["ffmpeg_revision"] != REVISION or not receipt["registered_names_match_stock"]
                or stock["registered"] != candidate["registered"]):
            raise ValueError(f"unexpected stock/candidate rosters in {path}")
        if pinned_receipt(media)["vive_revision"] != receipt["vive_revision"]:
            raise ValueError(f"media and build revisions differ for {name}")
        profiles[name] = {
            "source_revision": receipt["vive_revision"], "platform": [receipt["system"], receipt["architecture"]],
            "stock_and_candidate_registered": stock["registered"],
            "stock_checked_imports": sum(map(len, stock["callback_imports"].values())),
            "candidate_checked_imports": sum(map(len, candidate["callback_imports"].values())),
            "candidate_caller_objects": sorted(k for k, imports in candidate["callback_imports"].items() if imports),
            "evidence": [path, media],
        }
    return profiles


def inventory(source, work):
    if (source/"RELEASE").read_text().strip() != RELEASE:
        raise ValueError(f"expected FFmpeg {RELEASE}")
    config = (source/"configure").read_text()
    additions = current_claims(claim, lambda path: pinned_receipt(path, VIVE_BASE))
    claims = {**CLAIMS, **additions}
    profiles = [p for group in LIBRARY_PROFILES.values() for p in group.values()]
    def files_at(revision):
        return set(subprocess.check_output(["git", "-C", PORT, "ls-tree", "-r", "--full-tree", "--name-only",
                                            revision], text=True).splitlines())

    current_files = files_at(VIVE_BASE)
    historical_files = files_at(HISTORICAL_BASE)
    for revision, files, entries in [(HISTORICAL_BASE, historical_files, [*CLAIMS.values(), *profiles]),
                                     (VIVE_BASE, current_files, [*additions.values(), *CURRENT_AVUTIL_PROFILES.values()])]:
        for entry in entries:
            for path in entry["source"] + entry["evidence"]:
                if posixpath.normpath(posixpath.join("ports/ffmpeg", path)) not in files:
                    raise ValueError(f"claim file absent from Vive {revision}: {path}")
    for _, _, evidence in TOOLS.values():
        for path in evidence:
            if posixpath.normpath(posixpath.join("ports/ffmpeg", path)) not in current_files:
                raise ValueError(f"tool evidence absent from Vive {VIVE_BASE}: {path}")
    revisions = {rev for entry in CLAIMS.values() for rev in entry.get("source_revisions", [])}
    revisions.update(profile["revision"] for profile in profiles)
    for rev in sorted(revisions):
        subprocess.run(["git", "-C", PORT, "merge-base", "--is-ancestor", rev, HISTORICAL_BASE], check=True)
    rows = registry_rows(source, config, work, claims)
    pcm = pinned_receipt("pcm/registry-framing.json")["registry"]
    pcm_coverage = {}
    for row in (r for r in rows if r["family"] in pcm):
        names = {n for n in [*row["covered"], *row["unported_names"]] if n.startswith("pcm_")}
        observed = set(pcm[row["family"]])
        credited = {n for n in names if row["covered"].get(n, {}).get("status") == "partial_callback"}
        if credited != observed:
            raise ValueError(f"PCM callback names and the registered {row['family']} qualification disagree")
        pcm_coverage[row["family"]] = {"configurable": len(names), "observed_registered": len(observed),
                                       "configure_only": sorted(names - observed)}
    extras = reference_tables(source, config)
    filters = next(r for r in rows if r["family"] == "filters")
    if set(extras["always_registered_filters"]["names"]) & (set(filters["covered"]) | set(filters["unported_names"])):
        raise ValueError("mandatory filters already counted in the configurable registry")
    totals = {k: sum(r["by_status"][k] for r in rows) for k in STATUS}
    return dict(upstream=REVISION, release=RELEASE, vive_coverage_revision=VIVE_BASE, classification=STATUS,
                counting="Each configurable (family, name) has exactly one status, the strongest evidenced in the order shown. All applicable evidence cards remain attached, including native dispatch in other commands. Unported names are the complement. Additional tables are separate denominators.",
                configure_registered=sum(r["upstream_registered"] for r in rows), configure_by_status=totals,
                rows=rows, claims=claims,
                evidence_editions={HISTORICAL_BASE: list(CLAIMS), VIVE_BASE: list(additions)},
                combined_binary_profiles=binary_profiles(),
                pcm_registry={"evidence": "pcm/registry-framing.json", "by_role": pcm_coverage},
                complete_payload_claims=["g711", "pcm24", "linear_pcm", "qoi"],
                programs=programs(source, config), frontend_tables=frontend_tables(source),
                public_libraries=libraries(source, config),
                additional_tables=extras, fate=fate_scope())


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


def replace_summary(path, body):
    begin, end = "<!-- inventory-summary -->", "<!-- /inventory-summary -->"
    before, middle = path.read_text().split(begin)
    _, after = middle.split(end)
    return before + begin + "\n\n" + body + "\n\n" + end + after


def updated_guide(report):
    counts = report["configure_by_status"]
    lines = [
        f"At Vive `{report['vive_coverage_revision'][:8]}`, **{counts['source_owned']:,} of {report['configure_registered']:,} configurable FFmpeg roles have cleared full-source acceptance**. "
        f"Matched executions reached checked code for {counts['partial_callback']:,} registered roles. "
        f"Another {counts['partial_standalone']:,} have a qualified standalone profile and {counts['registered_unqualified']:,} have a registered implementation awaiting role-specific qualification. "
        f"The review found native dispatch alone for {counts['foreign_dispatch']:,} and no attributed implementation for {counts['unported']:,}. "
        "The inventory gives the source, scope and evidence for each covered name and lists every remaining name. [Machine-readable inventory](inventory.json) · "
        f"[Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/tree/{REVISION})",
        "",
        "| Upstream role | Names | Source-owned | Qualified callback | Qualified standalone | Registered, unqualified | Native dispatch only | Unported |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for row in report["rows"]:
        cells = [row["family"], f"{row['upstream_registered']:,}", *(f"{row['by_status'][s]:,}" for s in STATUS)]
        lines.append("| " + " | ".join(cells) + " |")
    lines.append("| **Total** | " + " | ".join(f"**{n:,}**" for n in [report["configure_registered"], *counts.values()]) + " |")
    return replace_summary(GUIDE, "\n".join(lines))


def updated_porting(report):
    counts = report["configure_by_status"]
    return replace_summary(
        PORTING, f"At Vive `{report['vive_coverage_revision'][:8]}`, {counts['source_owned']:,} of FFmpeg's "
        f"{report['configure_registered']:,} configurable role/name pairs have cleared full-source acceptance. "
        f"Matched executions reached checked code in {counts['partial_callback']:,} registered entries. "
        f"Another {counts['partial_standalone']:,} have qualified standalone profiles, "
        f"{counts['registered_unqualified']:,} have registered implementations awaiting role-specific qualification, "
        f"{counts['foreign_dispatch']:,} have only documented native dispatch, and {counts['unported']:,} remain unported. "
        "The three commands have partial coverage. All seven public library ABIs, four mandatory buffer filters and "
        "the full FATE matrix remain open. [Registry, tool, library and FATE inventory](results/inventory.md)"
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    source = p.add_mutually_exclusive_group()
    source.add_argument("--upstream", type=Path, help="clean pinned source tree")
    source.add_argument("--archive", type=Path, help="pinned codeload tarball (default: reference.py cache)")
    output = p.add_mutually_exclusive_group()
    output.add_argument("--out", type=Path, help="write full JSON (default: stdout)")
    output.add_argument("--write", action="store_true", help="update the checked-in JSON and generated documentation summaries")
    output.add_argument("--check", action="store_true", help="verify the checked-in JSON and generated documentation summaries")
    output.add_argument("--component", metavar="FAMILY:NAME", help="print the classification and evidence for one registry name")
    args = p.parse_args()
    if args.component and not args.upstream and not args.archive:
        report = json.loads(OUTPUT.read_text())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            report = inventory(upstream_source(args, Path(tmp)), Path(tmp))
    if args.component:
        family, sep, name = args.component.partition(":")
        row = next((r for r in report["rows"] if r["family"] == family), None)
        if not sep or not row or (name not in row["covered"] and name not in row["unported_names"]):
            p.error(f"unknown configure component {args.component!r}")
        item = row["covered"].get(name, {"status": "unported", "evidence": []})
        revisions = {key: rev for rev, keys in report["evidence_editions"].items() for key in keys}
        print(json.dumps({"family": family, "name": name, "status": item["status"], "declaration": row["declaration"],
                          "evidence": {k: dict(report["claims"][k], review_revision=revisions[k]) for k in item["evidence"]}}, indent=2))
        return
    body = json.dumps(report, indent=2) + "\n"
    if args.check:
        if OUTPUT.read_text() != body or GUIDE.read_text() != updated_guide(report) or PORTING.read_text() != updated_porting(report):
            raise SystemExit("inventory differs; regenerate with --write")
        print(f"{report['configure_registered']} configure names in {len(report['rows'])} families match both guides and the inventory.")
    elif args.write:
        OUTPUT.write_text(body)
        GUIDE.write_text(updated_guide(report))
        PORTING.write_text(updated_porting(report))
    elif args.out:
        args.out.write_text(body)
    else:
        print(body, end="")


if __name__ == "__main__":
    main()
