# Authoring the video transcode loop

A C11 author received the public behavior, the signature `bool vive_transcode(uint64_t pixfmt, uint64_t limit, uint64_t *frames)`, and permission to read the same FFmpeg host leaves used by Vive. The author submitted one file before compiling, running tests or reading the Vive driver. The C file includes its foreign leaf prototypes. The Vive implementation at `73f8847` was independently developed and tested as production code before this trial.

The job selects the first video stream, submits packets until the decoder needs room, receives a frame before retrying the same pending packet, and flushes the decoder at clean EOF. It stops at the requested frame limit, leaves a scalar result untouched on error, and releases every acquired handle and payload. A hard read or send error may return a complete frame prefix. The C author reported consulting only the host source and header. The main authoring difficulty was keeping ordinary draining, send retry and hard-error draining distinct while discharging every acquired resource.

The independent grader runs both orchestrators through the same public command, fixtures, host operations and pinned codec libraries. It records the first build, matched outputs, real backpressure, injected failures, resource lifecycle, and any repair separately. Token counts include complete source files with comments, using `o200k_base` and `cl100k_base`. Vive’s two modules include both its control flow and its declared native resource transitions. The comparison does not measure total agent work or establish relative first-attempt success rates. [First C submission](first.c) · [Vive driver](../../transcode/driver.vive) · [Vive resource types](../../transcode/media.vive)

The C file compiled and passed on its first submission. Its complete outputs, native traces and error prefixes agreed with the tested Vive driver across 15 byte comparisons, 15 real errors and 21 injected failures. The sanitizer builds repeated those results. [First grade](first-grade.json) · [Source counts and build revisions](results.json)

| Complete authored file | `o200k_base` | `cl100k_base` |
|---|---:|---:|
| C driver with native prototypes | 1,147 | 1,143 |
| Vive driver | 1,234 | 1,231 |
| Vive media types, imports and transitions | 1,699 | 1,695 |

With the same host and hybrid libraries, the checked command took 1.071×, 1.045× and 1.033× the C command’s median paired time on short QTRLE, long QTRLE and reordered MPEG-4. The MPEG-4 interquartile range crossed parity. Each measurement spans process startup through raw frame output. [Timings, dispersion and reproduction](../../results/transcode/bench.md)
