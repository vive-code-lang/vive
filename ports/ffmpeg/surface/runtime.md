# Runtime Surface Paeth in FFmpeg

The `paeth` function takes three Surface `Octet` arguments. This experiment builds one function for runtime calls using `emit-core-export`. The published frontend produces a checked Core Core procedure with three live word parameters and one vacant result. The native export returns a Boolean and stores the word result on success. Its caller supplies a valid, aligned result pointer. The emitted function checks each argument against 255 before predictor arithmetic. An out-of-range unsigned word takes the refusal exit and the native wrapper leaves the caller's result intact.

The scalar source and enclosing PNG rows come from `14940d7`. The stock decoder is FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Separate builds use its original callbacks, the frozen Core row file, and the same row file with the handwritten predictor replaced by an import of the generated Surface procedure. Both ordinary and Adam7 entry points keep the existing Core row-shape checks, filters, byte-view ABI and result counts. FFmpeg still supplies the PNG parser, decompression, pass and frame management, APNG composition and output conversion.

## Published result

The runtime Surface and direct Core functions agreed with stock FFmpeg on all 16,777,216 byte triples. Each refused 21 out-of-domain inputs with the caller's result word untouched. The registered Core and Surface builds each passed 4,559 direct row cases, including 17 refusals. The three upstream PNG FATE targets passed on all three builds. Their 39 retained images cross-decoded to 31,629,312 identical RGBA64 bytes per checked build. All 41 independent PNG/APNG streams (44 output frames) also matched their original pixels. [Published build and test receipt](runtime-published.json)

| Registered route | Images | Decoded rows | Calls to the imported Surface leaf |
|---|---:|---:|---:|
| PNG, ordinary | 17 | 319 | 3,579 |
| PNG, Adam7 | 21 | 641 | 3,531 |
| APNG, ordinary | 2 | 33 | 512 |
| APNG, Adam7 | 1 | 31 | 152 |

The 7,774 calls matched the number of bytes reconstructed on Paeth-filtered rows. Forcing just the imported leaf to refuse suppressed output on all four routes. A None-filter control still decoded its two expected bytes.

The complete Surface predictor is 488 bytes and 150 tokens. The direct Core predictor is 731 bytes and 208 tokens under both `o200k_base` and `cl100k_base`. Core/Surface is 1.39× for this scalar function, with the same accepted domain and native result boundary. [Surface predictor](paeth.vive) · [Matched direct Core predictor](runtime_core.vive)

## Reproduce

The callable frontend landed in `7124ab6`, followed by contract and regression updates in `596e644` and `223804f`. The published checkpoint uses both Surface and Core from `1301137954ef2a9fccb76c75dc51333ac42e6ffe`. Supply a Core project built from that revision with `lake build nativeC`. The runner extracts an unmodified, private, non-Git Surface tree and keeps the generated Core, C, objects and FFmpeg trees under the ignored build directory. The `check` action requires tiktoken and the matching Lean toolchain's `lake` on the path.

```sh
python3 ports/ffmpeg/surface/runtime.py all \
  --surface-revision 1301137954ef2a9fccb76c75dc51333ac42e6ffe \
  --core "$CORE_1301137" --core-revision 1301137954ef2a9fccb76c75dc51333ac42e6ffe \
  --out .research-cache/ffmpeg/surface-paeth-published \
  --report .research-cache/ffmpeg/surface-paeth-published/runtime.json
```

Every future `check` creates and prints a unique `check-evidence-*` directory under `--out`. It retains the invocation, working directory, nativeC path and supplied revision metadata; checked leaf-mapping output; generated trace/refusal sources plus the Core row file and diagnostic helpers; and raw per-image trace/refusal stderr with command/status records before checking assertions. A failed check retains its traceback there. The check's diagnostic executables, object files and generated image fixtures remain temporary. The historical JSON receipts below are unchanged; their earlier runs did not retain this new evidence packet.

The earlier candidate run used only the two reviewed compiler Python changes on the `8ee5dd1` Surface archive and Core `14940d7`. Its results are retained separately. [Candidate receipt](runtime-candidate.json)

The scalar native test compares every byte triple with `ff_png_filter_row` in the unmodified stock libavcodec. A two-pixel row reconstructs the first neighborhood value and exposes the predicted byte in the second pixel. A standalone direct Core control accepts the same words and domain and obeys the same output convention. The token comparison uses the complete scalar files, including comments, imports, domains and helper functions. The checked row loops, generated code and native test harness are outside that source-count comparison.

In a diagnostic relink, Core's actual checked import origin and entry-specialized procedure index identify the generated Surface leaf for each native row export. Compiler function-entry instrumentation counts calls to that precise function while the row wrapper records the filter and length. Counts must equal the number of reconstructed bytes on Paeth rows in each complete image. A second diagnostic link makes the imported leaf always refuse. Paeth images must then produce no frame on both decoder routes, while a None-filter control must still decode. The normal FFmpeg binaries have neither diagnostic modification.

Use `runtime.py --archive` to select the pinned FFmpeg archive and `--report` to save a fresh runtime result. This is a separate qualification from compiling the Surface predictor in isolation.
