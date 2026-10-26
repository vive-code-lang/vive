# Input identity at acquisition

The linked media commands compare an output against the descriptors FFmpeg actually opened. They preserve the original demuxer URL so the registered image2 demuxer still selects numeric sequences, literal percent signs and split-plane files. The implementation is `fc09155c15ee972453a04eae1f4735a66183d631`. The before-and-after control uses `0b7c70311617878a987bd61dd192677b0ff06bc1`. [Shared adapter](../../../media_io.c) · [Numbered-image and descriptor alias tests](../../../io_alias_check.py)

On macOS, the older binary overwrote the held input in four real commands after a symlink moved. The selected binary refused each overwrite. The encoder, decoder and remuxer also accepted a distinct neighboring output after the same move. A numbered image protects both an already opened member and the name a later member can still resolve to. The sparse-sequence control installs a replacement immediately before the old rollback would unlink it. On the selected binary that unlink never occurs, and the replacement keeps its name and link. [Before-and-after results](macos-races.json)

The native probes matched stock seekability, size, first packet bytes and PTS for six regular-file, file-URL, inherited-descriptor and pipe forms. A blocking read interrupted by a real signal and an empty inherited nonblocking descriptor each recovered and produced four MPEG-4 packets. In 192 calls within persistent processes, the open-descriptor count returned to its initial value after every success and refusal. The macOS client and checked exports were built with ASan and UBSan and linked against ordinary FFmpeg archives. [Protocol, ownership and filename results](macos-protocols.json)

## Reproduce the macOS schedules

Build the linked CLI from the selected and baseline sources against the pinned FFmpeg 8.1.1 libraries. The recorded checked compiler is `4f0088599786dac617866c53603416c915ac46da`. Pass the executable paths and an unmodified stock build with `ffmpeg` and `ffprobe`. The baseline is optional. The harness creates disposable fixtures, compiles a small dyld interposer and calls the real open, rename, read and unlink functions.

```sh
python3 ports/ffmpeg/results/io/acquisition/replay.py \
  --stock-build "$FFMPEG_STOCK" --app "$VIVE_FFMPEG" \
  --baseline "$OLDER_VIVE_FFMPEG" --report /tmp/vive-media-races.json
```

The same runner checks that a named output stays in its originally bound parent when the public directory symlink changes. Its four-frame pipe test holds the producer open through process exit. [macOS scheduling source](schedule.c) · [Replay driver](replay.py)

## Filesystem limits

The guard retains identities observed before output and checks each later actual input open. It checks declared image names before truncation and follows dangling source symlinks from their containing directories. A directory rename cannot redirect an already bound `openat`. Another writer can still change a future image name after inspection. If creation succeeds and a later identity or OS check fails, a newly created empty output may remain. The helper never unlinks a name on that failure path.

On the measured case-insensitive, Unicode-normalizing macOS volume, a decomposed uppercase spelling of a missing `Café-frame-3.png` was correctly refused. A distinct existing `Cafè-frame-3.png` remained writable, and a new `Cafè-frame-6.png` outside the sequence succeeded. When both names were absent, the conservative comparison also refused the distinct `Cafè-frame-3.png` because the unresolved prefixes shared the same ASCII suffix. This is an observable limit of the selected implementation.
