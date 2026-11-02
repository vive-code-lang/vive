# Registered subtitle benchmarks

These studies run FFmpeg 8.1.1 subtitle registrations on complete SRT, SAMI, ASS, SSA, WebVTT and MOV Text cues. The clients retain every cue, style, timestamp, encoded packet and stream error. Each study selects the Core issuer, Vive provider and FFmpeg translation units used at that development stage.

Prepare one study, then run its default case. The preparation cache is shared across studies.

```sh
export VIVE_FFMPEG_CACHE=/path/to/cache
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build subtitle-html-lifetime \
    --archive /path/to/ffmpeg-8.1.1.tar.xz --tool lake=/path/to/lean-4.19.0/bin/lake --cc clang
./benchmarks/bench study ffmpeg-port-subtitle-html-lifetime
./benchmarks/bench study ffmpeg-port-subtitle-html-lifetime -- --case isolated-srt-badsyntax.srt
```

Use `--all` to run every cue shape and arm in one study. Each `cases.json` names the fixture and the operation that Callgrind counts. Supply `--input media=/path/to/films` for an existing flat directory of the recorded media, or `--input fate=/path/to/fate-suite` for a FATE tree. To run the complete saved SDK clients on their original media, supply `--input original-official=/path/to/original` or `--input original-git=/path/to/original`.

| Study suffix after `ffmpeg-port-subtitle-` | Registered operation |
| --- | --- |
| `ass-ssa` | Decode and encode complete ASS and SSA cue histories, separately and together. |
| `html-service` | Count the initial checked `ff_htmlmarkup_to_ass` conversion on SRT, SubRip and SAMI cues. |
| `html-lifetime` | Compare the revised HTML conversion with the prior converter and native registration. Separate the callback from the complete packet lifetime. |
| `sami` | Decode the capability and multilingual SAMI samples through the registered decoder. |
| `srt-decoder`, `srt-encoder`, `srt-decimal` | Decode SRT/SubRip packets, emit styled subtitle packets, and measure decimal timestamp writing. |
| `subrip-render`, `subrip-reader` | Render encoded SRT/SubRip text and read packet boundaries through AVFormat. |
| `webvtt` | Compare native, raw-word and opaque-value WebVTT encoding on complete packet data. |
| `movtext-ambient`, `movtext-encoder` | Exercise MOV Text decoder state across packets and its registered encoder. |
| `movtext-frame`, `movtext-render`, `movtext-tables` | Compare frame decoding, text rendering and table parsing on tx3g and QuickTime cues. |

Every family has two Linux receipts. `qualified-linux.json.gz` contains the 230 source-built arm and cue measurements across all 15 families, along with the actual imported Vive symbols. `original-linux.json.gz` preserves the corresponding full SDK measurements from both release origins. The original rerun checked 460 arm, region and cue combinations across 872 Callgrind reports. Native and instrumented executions each matched their own recorded output. On 48 original combinations Callgrind changed the reported floating-point environment, which the clients expose in their traces.

On the bad-syntax SubRip sample, the source-built isolated conversion took 208,163 guest instructions in the native registration, 321,596 in the initial checked implementation and 259,904 after revising conversion. The complete revised packet lifetime took 661,212 instructions versus 609,603 in the same SDK with native conversion. These counts include four decoder lifetimes. The source-backed and full SDK receivers keep their own native controls and raw observations. [HTML conversion issue #231](https://github.com/vive-code-lang/vive/issues/231)
