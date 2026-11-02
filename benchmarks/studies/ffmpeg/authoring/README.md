# FFmpeg authoring replays

List the studies with `./benchmarks/bench study --area ffmpeg-authoring`. Each study reads the frozen Git sources, including comments and final newlines, and runs the original task-specific grading or source-accounting code. The two tokenizers are `o200k_base` and `cl100k_base`. Each receipt defines which whole files, C ranges, declarations or edit groups to count. No model is called during replay.

    ./benchmarks/bench study ffmpeg-authoring-encode --work /tmp/encode-authoring --out /tmp/encode-authoring.json
    ./benchmarks/bench study ffmpeg-authoring-pcm24 --evidence-only
    ./benchmarks/bench study ffmpeg-authoring-recode-source --out /tmp/recode-source.json

The encoder replay runs the original ordinary-build oracle against three previously built binaries. The first C submission should reproduce the exact two-packet output and five-packet stock expectation on a damaged Y4M input. Its grader-authored repair and the checked scheduler should agree on every graded field. The transcode study compares an independent first C submission with an existing checked production driver. The serial recode C control was written with the protocol and oracle available. On macOS the launcher feeds stdin and drains output concurrently, preserving the original pipe descriptors and per-command timeouts. The paired PCM24 and Paeth pilots each had an independently submitted C and Core file. The integrator wrote the mapped PCM24 follow-up after grading the first pair.

The first C hflip row and the checked release row run the original direct guard-page grader in ordinary and sanitizer builds. Its retained public command outcomes are separate from the first submission’s direct grade.

Use `--work` with a new directory to retain candidate source snapshots, full reports and logs. The scheduler studies use the original release-cache directory layout under `.research-cache/ffmpeg` in the primary checkout. Pass `--cache` to use a restored cache and `--stock-build` to select its FFmpeg 8.1.1 reference. For encode, `--release` points to a directory with `c-control-first` and `c-control-repaired` subdirectories. For transcode it points to the checked release and `--c-pair` selects the corresponding first C build. For recode it points to `serial-c-control`. The encoder and recode builders in `ports/ffmpeg/authoring` and the transcode relinker document the matched original binaries.

The PCM24 and Paeth studies compile the frozen submissions. PCM24 uses the cached pilot compiler for the first attempts. Paeth and the mapped PCM24 follow-up can use a newer storage-aware compiler. Pass `--native-c` and `--compiler-revision` for a particular first-submission compiler, or `--mapped-native-c` and `--mapped-compiler-revision` for the mapped follow-up. The fresh grade records the compiler revision. The original outcome stays available separately.

The source-accounting studies use the named Git objects and tiktoken 0.13.0. The original two-stream AV counter checks that exact version. They reconstruct the historical inputs and count whole files and edit groups using the archived accounting methods. The resource-form study reapplies all 18 variants and checks the encoder's expanded source. Its original native and sanitizer qualifications remain in their linked receipts. Use `--evidence-only` on the six media-grading studies to recount sources and inspect retained outcomes without executing the media tools.

## Static source accounting

`ffmpeg-authoring-container-source` recounts 11 AVI and nine AIFF files at their original public revisions, including eight group totals. `ffmpeg-authoring-codec-source` reproduces 84 whole-file and named-range rows, nine exit-spelling controls and the before/after IMA step declaration. Its original counters use two upstream files, `libavcodec/pcm.c` and `libavcodec/pcm_tablegen.h`, from FFmpeg 8.1.1. The first replay fetches these files if the pinned source tree is absent. An existing tree can be supplied with `--upstream DIR`.

`ffmpeg-authoring-av-source` runs the two-stream AV counter against the direct parent of `b9d23b1ee`. It reports checked source changes, native adapters, command wiring, verification and documentation separately, including the incremental cost of new tracing and the size of complete checked modules. Each replay checks its returned counts against its historical receipt.
