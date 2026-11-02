# FFmpeg authoring replays

List the ten studies with `./benchmarks/bench study --area ffmpeg-authoring`. Each study reads the frozen Git sources, including comments and final newlines, and runs the original task-specific grading or source-accounting code. The two tokenizers are `o200k_base` and `cl100k_base`. The measurements count source files individually. No model is called during replay.

    ./benchmarks/bench study ffmpeg-authoring-encode --work /tmp/encode-authoring --out /tmp/encode-authoring.json
    ./benchmarks/bench study ffmpeg-authoring-pcm24 --evidence-only
    ./benchmarks/bench study ffmpeg-authoring-recode-source --out /tmp/recode-source.json

The encoder replay runs the original ordinary-build oracle against three previously built binaries. The first C submission should reproduce the exact two-packet output and five-packet stock expectation on a damaged Y4M input. Its grader-authored repair and the checked scheduler should agree on every graded field. The transcode study compares an independent first C submission with an existing checked production driver. The serial recode C control was written with the protocol and oracle available. On macOS the launcher feeds stdin and drains output concurrently, preserving the original pipe descriptors and per-command timeouts. The paired PCM24 and Paeth pilots each had an independently submitted C and Core file. The integrator wrote the mapped PCM24 follow-up after grading the first pair.

The first C hflip row and the checked release row run the original direct guard-page grader in ordinary and sanitizer builds. Its retained public command outcomes are separate from the first submission’s direct grade.

Use `--work` with a new directory to retain candidate source snapshots, full reports and logs. The scheduler studies use the original release-cache directory layout under `.research-cache/ffmpeg` in the primary checkout. Pass `--cache` to use a restored cache and `--stock-build` to select its FFmpeg 8.1.1 reference. For encode, `--release` points to a directory with `c-control-first` and `c-control-repaired` subdirectories. For transcode it points to the checked release and `--c-pair` selects the corresponding first C build. For recode it points to `serial-c-control`. The encoder and recode builders in `ports/ffmpeg/authoring` and the transcode relinker document the matched original binaries.

The PCM24 and Paeth studies compile the frozen submissions. PCM24 uses the cached pilot compiler for the first attempts. Paeth and the mapped PCM24 follow-up can use a newer storage-aware compiler. Pass `--native-c` and `--compiler-revision` for a particular first-submission compiler, or `--mapped-native-c` and `--mapped-compiler-revision` for the mapped follow-up. The fresh grade records the compiler revision. The original outcome stays available separately.

The four source-cost studies need the named Git objects and Python with tiktoken. They reconstruct the historical inputs and count whole files and edit groups using the archived accounting methods. The resource-form study reapplies all 18 variants and checks the encoder's expanded source. Its original native and sanitizer qualifications remain in their linked receipts. Use `--evidence-only` on the six media-grading studies to recount sources and inspect retained outcomes without executing the media tools.
