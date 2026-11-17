# G.722 and G.726 ADPCM

The registered FFmpeg G.722, G.726 and G.726LE encoders and decoders call checked Vive Surface procedures. FFmpeg owns its contexts, options, packet and frame allocation, timestamps and error reporting. Both providers support native-endian S16 PCM.

- **G.722** uses the two subband predictors and the 24-sample quadrature mirror filter for encoding and decoding. The decoder supports 6-, 7- and 8-bit codewords. The encoder writes 8-bit codewords with either the greedy quantizer or FFmpeg's trellis search at depths 1–16. The search preserves the visible output of FFmpeg's partial backtrace at a frame boundary and writes within the packet's logical length.
- **G.726 and G.726LE** share the floating-point predictor representation, quantizer and state update at 2, 3, 4 or 5 bits per sample. Each registration uses its own bit order. Flushing mirrors FFmpeg's partial predictor reset, including the history fields that survive it.

## Build and compare

Run the standalone provider build from the repository root. Replace the paths below with the pinned FFmpeg archive, a scratch directory and the FATE sample root. Run the same commands with `codec=g726` for G.726 and G.726LE.

```sh
codec=g722
port=ports/ffmpeg/adpcm/telephony
archive=/path/to/ffmpeg-n8.1.1.tar.gz
out=/path/to/scratch
samples=/path/to/fate-suite
python3 "$port/$codec/build.py" stock --archive "$archive" --out "$out/$codec"
python3 "$port/$codec/build.py" vive --archive "$archive" --out "$out/$codec"
python3 "$port/check.py" --codec "$codec" --stock "$out/$codec/stock" \
  --vive "$out/$codec/vive" --samples "$samples" --out "$out/$codec/results"
```

The checker reads FFmpeg's FATE reports, inspects the registered callers' native imports and compares their complete public send/receive transcripts. The G.722 decoder case reads `g722/conf-adminmenu-162.g722` under the sample root. The other five cases use FATE's generated PCM inputs. [FFmpeg voice tests](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/tests/fate/voice.mak) · [G.722 voice sample](https://fate-suite.ffmpeg.org/g722/conf-adminmenu-162.g722)

On macOS arm64, all six FATE comparisons passed on both builds. The public transcripts matched in all 64,563 G.722 bytes and all 103,102 G.726/G.726LE bytes, including buffer refusals, drain and flush, retained references, and trellis changes between packets. [Recorded run](qualification.json)

The Surface codec sources adapt FFmpeg 8.1.1 under LGPL-2.1-or-later. Their source files retain the upstream attributions. [FFmpeg license](../../upstream/licenses/COPYING.LGPLv2.1)
