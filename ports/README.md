# Porting programs to Vive

FFmpeg and DefraDB should ultimately run their production behavior in checked Vive. That includes parsing, algorithms, error handling, resource lifetimes and the code that decides what runs next. Put reusable behavior in Vive libraries. A native executable may use operating-system interfaces for files, networking or threads. Keep those interfaces narrow enough that the program’s policy stays in Vive.

A Rust or C host lets us replace one path at a time and compare it with the original program. Track what the deployed path actually executes, including fallbacks for unsupported inputs. C generated from a checked Vive body is compiled Vive. Calling an upstream implementation from Vive leaves that behavior with the upstream library. A stock binary used only as a test oracle is a test dependency.

For each replacement, identify the public command or API, the inputs it handles, the source that now owns the behavior and the foreign calls it still uses. Exercise that path against the pinned upstream implementation, including observable refusals and partial effects. When the port needs a hand-written foreign algorithm because Vive cannot express it, preserve a small executable example for the language team. A facility that handles the example should also work for independently written libraries.

- FFmpeg records the active codec, format or filter registration and the work each callback still delegates. [Port and upstream revision](ffmpeg/README.md) · [Component inventory](ffmpeg/results/inventory.json)
- DefraDB has a [Rust integration and upstream pin](defradb/README.md), plus a separate [bounded native document service](defradb/natural_rest_server/README.md). The integration guide identifies the checked procedures and the responsibilities retained by Rust. Neither path establishes whole-database parity.

## Test a change through the public caller

Start with `./dev build` and repeat it after changing the compiler. While
editing a port, keep the build directory so `./dev consumer` can reuse objects.
For the REST point planner, this command builds the provider used by the server
and checks the plan obtained from its C API.

```sh
./dev consumer defradb plan --build /tmp/point-candidate
```

Use `--stock DIR` to compare against a separately built reference. For FFmpeg,
`./dev consumer ffmpeg --help` describes how to rebuild a package inside an
existing configured build. [Vorbis setup and example](ffmpeg/vorbis/README.md#build-and-iterate)

When a comparison saves a failing case, pass `--case DIR` to the consumer
command to retry that input after each edit. To compare existing builds, use
`./dev replay CASE --stock STOCK --build CANDIDATE`. Add `--reduce OUTDIR` to
save a smaller input that preserves the failure. [Capturing and reducing cases](observations.md)
