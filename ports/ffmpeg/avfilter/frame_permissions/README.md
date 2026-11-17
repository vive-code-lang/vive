# Audio and video frame permissions

The FFmpeg 8.1.1 filters `aperms` and `perms` select read-only or writable audio and video frames. [permissions.vive](permissions.vive) implements all five modes, uses the shared [lagged Fibonacci generator](../../avutil/lfg/lfg.vive) for seeded choices, and manages the lifetime of each input and output shell. FFmpeg supplies entropy for an unspecified seed, tests buffer writability, clones or copies a frame on request, and delivers it to the next filter.

When a writable copy fails, the filter returns FFmpeg's allocation error and releases its input. The stock filter leaks that reference. [The public API probe](check_frame.c) holds a second reference to a normal audio frame, forces the copy allocation to fail and checks that the original buffer is released after the graph closes.

Run `python3 -m avfilter.frame_permissions.check STOCK/ffmpeg VIVE/ffmpeg --api` with `ports/ffmpeg` on `PYTHONPATH`. The command compares the actual audio and video frame streams, access decisions across two RNG ring wraps, runtime option changes and timeline bypass. The CLI first requests writable input so decoder reference lifetimes cannot change the comparison. The API probe separately controls writable and shared inputs. The upstream target `fate-filter-volume` uses unseeded random audio permissions.
