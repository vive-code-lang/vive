# Porting programs to Vive

FFmpeg and DefraDB should ultimately run their production behavior in checked Vive. That includes parsing, algorithms, error handling, resource lifetimes and the code that decides what runs next. Put reusable behavior in Vive libraries. A native executable may use operating-system interfaces for files, networking or threads. Keep those interfaces narrow enough that the program’s policy stays in Vive.

A Rust or C host lets us replace one path at a time and compare it with the original program. Track what the deployed path actually executes, including fallbacks for unsupported inputs. C generated from a checked Vive body is compiled Vive. Calling an upstream implementation from Vive leaves that behavior with the upstream library. A stock binary used only as a test oracle is a test dependency.

For each replacement, identify the public command or API, the inputs it handles, the source that now owns the behavior and the foreign calls it still uses. Exercise that path against the pinned upstream implementation, including observable refusals and partial effects. When the port needs a hand-written foreign algorithm because Vive cannot express it, preserve a small executable example for the language team. A facility that handles the example should also work for independently written libraries.

- FFmpeg records the active codec, format or filter registration and the work each callback still delegates. [Port and upstream revision](ffmpeg/README.md) · [Component inventory](ffmpeg/results/inventory.json)
- DefraDB records the checked procedures and the responsibilities still held by Rust for each query, storage and replication path. [Port and upstream revision](defradb/README.md)
