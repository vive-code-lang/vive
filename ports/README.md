# Porting programs to Vive

Vive replaces parts of FFmpeg and DefraDB one public operation at a time.
The patched upstream programs call Vive through their existing interfaces.
The standalone commands support their own sets of formats and requests.
Start with the program your users run.

| What you want to run | Where to start |
| --- | --- |
| Convert, inspect or play media with the standalone commands | [`vive-ffmpeg`, `vive-ffprobe` and `vive-ffplay`](ffmpeg/README.md). Each component guide gives its supported formats. |
| Exercise a Vive codec, filter or format through FFmpeg | [Registered integrations](ffmpeg/upstream/README.md) and [configured FFmpeg builds](ffmpeg/upstream/media.md). Check which provider is enabled in your build. |
| Run a Rust DefraDB server with Vive query or storage operations | [DefraDB integration](defradb/README.md). The installer applies selected replacements to a separate checkout of the pinned Rust source. |
| Create documents and query them locally | [Native document service](defradb/natural_rest_server/README.md). Start the server, send a request and check its supported GraphQL operations. |

## Test a change through the public caller

For a quick example, check the native document service's GraphQL planner.
From the repository root, with Python 3.11+, Clang and the
[Core toolchain](../core/README.md#try-it), run the following commands.

```sh
./dev build nativeC
point_work=$(mktemp -d)
./dev consumer defradb plan --build "$point_work"
```

The command links the service's planner into a C client called `point-probe`.
It compares the client's plans for flat `Book` selections against an
independent model, including name ownership, aliases and conflict errors. On
agreement, the JSON includes `"qualified": true` and
`"reference": "book-fields"`. This check ends at the plan. Use the
[service guide](defradb/natural_rest_server/README.md) to exercise HTTP and
storage. Reuse the build directory while editing, and rebuild `nativeC` after
compiler changes.

For FFmpeg, [configure a Vorbis provider](ffmpeg/vorbis/README.md#build-and-iterate)
and compare its registered encoder, decoder and parser with the same codec
in an independent FFmpeg build. For either port, [capture, replay and reduce a
mismatch](observations.md) to get a smaller failing input. The
[test map](../docs/repository-architecture.md) lists the unit, binding and
upstream suites for broader checks.

## Document the replacement

The goal is for checked Vive code to own the program's parsing, algorithms,
error handling, resource lifetimes and control flow. Put reusable operations
in Vive libraries and keep OS calls for files, sockets and threads behind
narrow interfaces. C generated from checked Vive is part of the port. A
callback that delegates to a handwritten C or Rust routine still depends on
that routine in production. A stock build used as a reference during testing
is a test dependency.

Update the component guide with the change. Give the public command or API,
its accepted inputs, the registration or build option that selects the Vive
worker, and the behavior still handled by the host, including fallbacks.
Link the worker and the test that reaches it. State what the caller observes
on success and refusal, including partial effects. If Vive cannot yet express
the operation, give the language team a small executable example.

Link a dated comparison for measured results and identify its upstream
revision, configuration and workload. Keep the component guide focused on
how to use and test the current path. See the [documentation
standard](../docs/documentation.md) and [evidence storage
guide](../docs/artifacts/README.md).
