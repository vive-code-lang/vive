# AVOption help listing

`--enable-libvive-opt-listing` runs `av_opt_show2` through Surface in FFmpeg 8.1.1. It selects rows by their include and reject flags, lists named constants under the option’s unit, queries ranges, and formats defaults. Constants can supply a default name even when their own flags exclude them from the listing. The 512-byte limit for a flag-name string and the hexadecimal fallback on allocation failure follow the upstream implementation.

Each logged fragment reaches the caller’s callback with its original format string, arguments, level, and context. Surface rereads the option between callbacks. An application can change a mutable descriptor during a range query or log callback, and later fragments reflect those changes. The C adapter accesses FFmpeg’s object layouts and calls its lookup, range, formatting, allocation, and logging APIs. Enabling the [option renderer](../option_render/) also sends boolean and duration spellings through its checked implementation.

## Stock comparisons

The [public client](public.c) records callback format strings and text, query order, the caller’s logger, and its adjusted log level. It exercises include and reject masks, child enumeration, units, overlapping flags, range refusal, range lists, allocation refusal, nullable and array defaults, and callback changes to a descriptor.

| Workload | M5 arm64 | Xeon x86-64 |
| --- | --- | --- |
| Public client | 828 records, 28,570 bytes | 828 records, 28,554 bytes |
| Original FATE `fate-opt` | 22,165 bytes | 22,165 bytes |
| `ffmpeg -h full` | 182,707 bytes | 917,556 bytes |
| `ffprobe -h full` | 43,782 bytes | 117,114 bytes |
| H.264 decoder help, ffmpeg / ffprobe | 803 / 777 bytes | 803 / 777 bytes |
| MOV demuxer help, ffmpeg / ffprobe | 2,174 / 2,148 bytes | 2,174 / 2,148 bytes |

Each command exited 0 and matched stock byte-for-byte on its host. The comparisons replaced `libavutil/opt.o` in each host’s configured static archive and relinked both applications. A separate M5 configuration enabled the listing and rendering packages together and passed `make fate-opt`. The public client and original FATE test also passed ASan and UBSan on both hosts. Those runs instrumented the client, replacement object and checked roots, with the other FFmpeg objects from the stock build.

To reproduce the callback comparison, run the shared [client comparator](../compare_client.py) with this directory’s `public.c` and the stock and checked build directories. Use `make fate-opt` in each configured build for the upstream reference.
