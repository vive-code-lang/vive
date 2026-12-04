# Video fixtures

The [C++](ranges.hpp) and [Rust](ranges.rs) helpers check the memory ranges passed to the native controls. Empty ranges need no storage, read-only ranges may overlap, and a writable range must be disjoint from every other nonempty range. The planar conversion and transpose manifests copy both helpers into their build directories. [Planar bands](../../swscale/video_swscale_planar/README.md) · [Padded transpose](../transpose/README.md)

## QOI packets and expected pixels

Each pair contains the first 12 rows of a 128 × 96 RGBA image. Stock FFmpeg 8.1.1 encoded those rows as a 128 × 12 QOI packet. The raw file holds the 6,144 bytes the decoder should return. [Original pixel generator](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/upstream/qoi_timing.py) · [Capture script at the frozen revision](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/ports/ffmpeg/video/video_common/fixtures.py)

| Image | Encoded packet | Decoded pixels |
| --- | --- | --- |
| Four-color repeating pattern | [qoi-repeating.qoi](qoi-repeating.qoi) | [qoi-repeating.rgba](qoi-repeating.rgba) |
| Noisy image derived from FFmpeg’s `tests/reference.pnm` | [qoi-noisy.qoi](qoi-noisy.qoi) | [qoi-noisy.rgba](qoi-noisy.rgba) |

The resident QOI study uses both pairs for encoding and decoding with an open codec. The command-line decode study uses the noisy packet and measures the entire process, including demuxing and output. [Resident study](../../../../../studies/ffmpeg/registered.py) · [Command-line study](../../../../../studies/ffmpeg/recipes.py) · [FFmpeg license notices](../../../../../../docs/third-party/ffmpeg-8.1.1)

The frozen video fixture guide records the earlier H.264, PNG, CYUV, JPEG, VP8 and CABAC corpora. Run its capture commands from the linked revision, which includes their generators and inputs. [Frozen fixture guide](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/ports/ffmpeg/video/video_common/README.md)
