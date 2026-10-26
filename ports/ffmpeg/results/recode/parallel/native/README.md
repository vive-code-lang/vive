# Native admission and worker lifetime

On Apple M5 Max, the default and ASan/UBSan clients each completed 32 jobs on two concurrent caller threads. Sixteen succeeded and sixteen refused an output that pointed to the open input. The process held three file descriptors both before and after each run. The input files remained intact. Both outputs matched the serial command in stream and packet metadata, encoded packets, display order and every decoded YUV byte. [Raw observations](macos-arm64.json) · [Caller and role probe](command_probe.c)

Each caller reused its own input and frame limit for eight successful and eight refused jobs. One encoded four pictures from a 29-picture input. The other encoded two from a three-picture input. The harness also called both generated stage exports outside a registered worker, using both zero and a nonzero selector. Every call refused and preserved its scalar output sentinels. The descriptor check covered descriptors 0 through 1,023. Each successful command launched a real decoder worker and kept its encoder on the caller thread. The independent transfer and full-command probes inspect the picture owners and packets. [Transfer audit](../transfer-audit/README.md) · [Command oracle](../../../../recode/parallel_check.py)

On macOS, the existing IO interposer renamed the input symlink immediately after FFmpeg opened its original file. It confirmed the open descriptor's device and inode. With the held file as the destination, both public profiles refused and preserved all 4,177 source bytes. With the symlink's new target as the destination, both succeeded and wrote a stock-equivalent 1,149-byte clip. The diagnostic profiles also rejected exactly one operation at each selected allocation, free and unref ordinal. Ordinal 99 did not occur and the command succeeded. [Open interposer](../../../io/acquisition/schedule.c)

On Linux x86-64, a separate interposer replaced the **output** directory entry immediately after its writable descriptor was acquired. Twelve successful commands kept writing to their original descriptor, matching stock across all 29 packets and pictures. The six third-write failures left 918 bytes there, and six forced queue cancellations left 610 bytes. In every replacement case the original input and the file now named by the output path retained their bytes. Four additional jobs refused a rotated stream before opening the output. [Normalized Linux rows](linux-x86_64.json) · [Linux schedule and library origins](linux/README.md)

The join probe deliberately makes the launcher's `pthread_join` return `EINVAL` while the real decoder thread still holds its command context. The decoder waits until the error is injected before finishing TLS cleanup. Both public builds returned a command failure after observing the worker's cleanup. Only the launcher translation unit receives the substituted join and cleanup calls. Both generated Vive stages and FFmpeg perform the normal media operations. The full-command checker separately exercises a real `EPIPE` with its input writer still open. [Join probe](join_probe.c) · [Command oracle](../../../../recode/parallel_check.py)

## Replay

Use the four registered parallel build directories `public`, `diagnostic`, `public-sanitized` and `diagnostic-sanitized`. Pass the pinned FFmpeg build containing the same libraries that linked the clients, its matching stock FFmpeg/ffprobe build, and the serial Vive client. The probes build the native adapter from the current checkout and link the checked stage objects from the supplied public profiles. By default the runner generates its two stock inputs locally. `--fixtures` can point to the stock recode checker's existing work directory.

```sh
python3 ports/ffmpeg/results/recode/parallel/native/replay.py \
  --profiles "$VIVE_PARALLEL_BUILDS" --ffmpeg-build "$FFMPEG_HYBRID_BUILD" \
  --stock-build "$FFMPEG_STOCK_BUILD" --serial-app "$VIVE_SERIAL_APP" \
  --report /tmp/vive-parallel-native.json
```

The retained M5 result used FFmpeg 8.1.1, Core compiler `07ba336` and the opt-in source at `c2be66d`. The portable replay regenerated the fixtures and reproduced every retained command and join row against that source. It compares media against same-host controls. On other POSIX hosts it runs the simultaneous jobs, same-input refusals, role sentinels, fault ordinals and join case. The input-name schedule in this runner uses macOS dyld. The separately recorded Linux output-name schedule uses the glibc preload hook. ASan and UBSan instrument the client and native probes. The registered FFmpeg libraries keep their original build flags. [Replay](replay.py) · [Source and compiler mapping](../source.json)
