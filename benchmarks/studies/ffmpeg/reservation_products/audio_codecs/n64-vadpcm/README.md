# Registered Nintendo 64 VADPCM decoder

Read both test recordings published by the VADPCM author at the pinned depp/vadpcm revision. The compressed AIFC supplies an actual four-predictor book and 803 nine-byte blocks. The independent PCM AIFF supplies all 12,848 expected samples. The original counter covers 1, 8, 128 and 803 blocks. The public resident client replays one block or the entire stream in a preloaded context and checks the first frame after close.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build n64-vadpcm --cache /tmp/vive-ffmpeg --repo . --cc clang --jobs 8
./benchmarks/bench study ffmpeg-port-n64-vadpcm -- --cache /tmp/vive-ffmpeg
./benchmarks/bench study ffmpeg-port-n64-vadpcm -- --cache /tmp/vive-ffmpeg --job official-author-whole-instructions --artifacts /tmp/vive-n64-vadpcm-sample
```

The prepared default took 0.68 seconds on an Intel Xeon Platinum 8573C. The full qualification covered 24 jobs, 72 arm outputs and 144 observations. Supply the original media during preparation with `--input NAME=PATH`. This study accepts aifc and aiff. The manifest lists source pins, download URLs, expected output witnesses and the default job. [Study manifest](study.json).

The pristine upstream decoder produces a different waveform. The corrected native role repairs its predictor index and rounding. Four checked registrations retain the initial, cached, R39 and R40 programs. On the whole recording R40 consumed about 30% more marked instructions than corrected native C, while the paired resident elapsed difference was 2–4%. The original one-block and whole-stream elapsed experiments used more repetitions than the bounded replay.

The compact report identifies each measurement's units and reference arm. The compressed table retains every fresh observation. The historical table preserves the original receiver and available controls. [Fresh report](results/xeon-8573c.json) · [Fresh observations](results/samples.jsonl.gz) · [Historical measurements](results/historical.json) · [Notices](NOTICE).

The shared preparation guide lists the two upstream source archives and Linux tools. [Audio study setup](../README.md).

To compare Core before and after unification on the same registered program, prepare with `--arm issuers` and select an `-issuers` job. [Matched issuer commands](../ISSUER_COMPARISON.md).

The two unification issuers used exactly 922,189 marked instructions, against 592,505 for corrected native C. Post-unification resident time was 15.5–18.5% higher than corrected C on both SDKs and CPU affinities. Replacing only adpcm_decode_channel_with_extra.o with the historical R40 member lowered the count to 769,723. The reverse substitution raised R40 to 922,193. Every waveform byte matched. [Matched comparison](results/issuer-pair.json) · [Individual observations](results/issuer-pair-samples.jsonl.gz).

Run the bidirectional object substitution with `python3 -I benchmarks/studies/ffmpeg/reservation_products/audio_codecs/n64-vadpcm/member_probe.py --cache /tmp/vive-ffmpeg --artifacts /tmp/n64-members` after preparing the issuer comparison. [Object substitution results](results/member-substitution.json).

The earlier `1ff4112a` / `f744557e` experiment uses `ffmpeg-n64-literal-calls`. It restores the eight-call source and measures the independent lower-four, upper-four and eight-site controls through this SDK. [Original compiler and callback study](../../../../core/literal_calls/README.md)
