# Bounded registered image studies

These eleven studies run 43 representative jobs by default. Their complete original grids contain 340 jobs. Both paths use the registered FFmpeg programs, the original sources and output checks. The times below measure the whole study command after its native programs were prepared on a Xeon Platinum 8573C. They include startup, qualification and collection of the selected samples. Each result also retains the native operation or guest instruction unit.

| Study (prefix `ffmpeg-port-`) | Default jobs | Full jobs | Prepared default | Measured full |
| --- | ---: | ---: | ---: | ---: |
| `alias-pix` | 4 | 14 | 6.441 s | 18.425 s |
| `alias-pix-byte-fill` | 3 | 44 | 11.164 s | 168.550 s |
| `cyuv-row-packing` | 3 | 14 | 3.565 s | 60.241 s |
| `cyuv-stride` | 8 | 80 | 3.695 s | 33.682 s |
| `loco-predictors` | 4 | 24 | 4.488 s | 47.606 s |
| `vcr1-decode` | 4 | 16 | 4.533 s | 37.220 s |
| `vcr1-byte-lowering` | 3 | 10 | 3.829 s | 15.737 s |
| `xwd-tight` | 4 | 64 | 1.428 s | 21.929 s |
| `smc-encoder` | 3 | 3 | 11.093 s | 84.275 s |
| `rawvideo-callback` | 1 | 9 | 6.853 s | 85.835 s |
| `fits-signed16` | 6 | 62 | 0.958 s | 16.715 s |

Alias PIX crosses the one-byte run-count boundary at 255 and 256 pixels and keeps a three-byte RGB control. CYUV compares shared and separate planes at identical geometry for both its cycle and full run observations. LOCO retains two films and the predictor output. VCR1 retains the source-matched registered, file, pipe and packed-byte controls. The XWD default decodes an Xorg 53×37 eight-bit window, encodes and pipes a 320×192 24-bit window, and runs its numbered transcode. RawVideo runs its registered callback and ownership/refusal checks for a 31×17 RGB24 frame. FITS includes the signed, padded row and independent registered encode/decode products.

SMC runs the complete 120-frame film through file and faststart pipe inputs. Its bounded instruction job profiles `smc_encode_frame` and callees on the first keyframe and its following delta frame. Across all four source/SDK roles, the 8,085- and 7,119-byte encoded packet payloads and all 460,800 decoded RGB24 bytes matched the corresponding prefix of the full film. Both upstream editions counted 41,456,778 guest instructions for stock and 12,667,580 for checked. The full `film-file-guest` job still counts all 120 frames.

Use the shared source preparation and build recipes for the selected family. A prepared cache is reusable across normal, individual and complete study runs. `--job NAME` chooses a single workload, and `--all-jobs` restores the original set and repetitions. For example, after building SMC, run the registered program with the original media under its upstream FATE names. The driver makes the faststart MOV itself, or accepts a prebuilt copy using `--input faststart=FILE`.

```sh
./benchmarks/bench study ffmpeg-port-smc-encoder -- --cache "$cache" --sources "$sources" \
  --input media="$fate" --artifacts "$out/smc-default"
./benchmarks/bench study ffmpeg-port-smc-encoder -- --cache "$cache" --sources "$sources" \
  --input media="$fate" --all-jobs --artifacts "$out/smc-full"
```

CYUV/Aura and RawVideo accept the same `--input media=DIR` root. Their original files are `cyuv/cyuv.avi`, `auravision/SOUVIDEO.AVI` and `r210/r210.avi`. Individual overrides remain available as `cyuv`, `aura` and `r210`. SMC uses `smc/cass_schi.qt`. External inputs keep their upstream distribution terms. [Source and SDK preparation](../README.md) · [Older image films](OLDER.md) · [FITS signed rows](../image_rows/fits-signed16/README.md) · [Full measurements and output grades](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/ffmpeg/registered-image-defaults.json.gz)
