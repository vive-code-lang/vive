# Registered Aura 2 packet and film decoding

This study decodes both 320×180 YUV422P frames from the original Aura 2 AVI. Its resident client preloads the packets and times the registered `avcodec_send_packet` and `avcodec_receive_frame` calls. The file and pipe jobs clock the whole FFmpeg command. Each arm must produce the same 230,400 active plane bytes as an independent signed-nibble reconstruction before timing begins.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build aura2 --jobs 8
./benchmarks/bench study ffmpeg-port-aura2
./benchmarks/bench study ffmpeg-port-aura2 -- --all-jobs --rounds 8 --artifacts /tmp/vive-aura2-clocks
./benchmarks/bench study ffmpeg-aura2-controls -- --full --artifacts /tmp/vive-aura2-controls
```

Preparation uses Linux, Clang, GNU Make, zlib and Lean 4.19.0. Use `--tool lake=/path/to/lake` to select Lean. The checked provider at `0cac70050` and issuer at `918b011b` reconstruct from two public Git bases and the retained project sources. The builder fetches the pinned FFmpeg Git and release archives and the FATE film. For offline use, pass `--archive PATH`, `--tool official-archive=PATH` and `--tool samples=DIR` with `auravision/salma-hayek-in-ugly-betty-partial-avi` below that directory. Use the same `VIVE_FFMPEG_CACHE` for preparation and execution. [FFmpeg AuraVision FATE input](https://fate-suite.ffmpeg.org/auravision/)

The original experiment retained 72 paired groups from 84 attempts and 1,344 real children. It compared the Git caller-local and release external registrations with their respective stock products. Its resident jobs used 64 passes over the two-packet film. The bounded receiver uses 16 passes and keeps both original frames for every whole-process job. The default Git resident and pipe jobs took 0.24 seconds together. All six jobs with eight paired rounds took 0.54 seconds on the Xeon. The original broad release SDK and the fresh, focused SDK have separately qualified products and measured rows. [Qualification](qualification.json) · [Clean public build](../../../../../results/2026-11-02-history/evidence/ffmpeg/bmp-aura2-public-build.json) · [Registered clocks](measurements.tsv)

The controls call the original AVCodec frame client to observe borrowed packet padding, refusal and frame ownership. They also reissue the original source edit that moves the delta table from byte 16 to byte 17. Both FFmpeg source distributions match the independently predicted 113,939 changed bytes in the first frame and 113,928 in the second for file and pipe input. These observations run outside the packet clock.

The original C clients and upstream patch context retain their FFmpeg license. The staged source includes the original project and applicable FFmpeg notices. The FATE film is fetched separately.
