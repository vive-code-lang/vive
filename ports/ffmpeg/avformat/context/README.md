# Format contexts, streams and groups

`--enable-libvive-format-context` selects Surface for context and stream construction, child class enumeration, stream group membership and disposition lookup. FFmpeg supplies typed field access, data tables, allocation and I/O. The normal `options.o` calls twelve checked procedures.

Each constructor holds its fresh allocation in a Surface resource until initialization succeeds. A stream or group reserves array capacity first and joins the format context only at commit. A failed initializer returns the resource to `publish_or_discard`, which calls its FFmpeg destructor. The public constructor returns a null address. [Construction protocol](../../../../core/std/construction.vive)

The group tag selects the payload destructor. The adapter sets that tag when it has acquired the corresponding payload, so every intermediate state is safe to free. This matters for tile grids, where stock 8.1.1 dereferences the missing payload on allocation failure.

`check.c` exercises public input/output streams and all four group kinds. `faults.c` refuses a selected allocation through linker wrapping. For a refused group constructor it also repeats the operation with a live group already in the context, checks that the original group survives and retries with allocation enabled.

## Compare the public constructors

After [building the pair](../../libraries.md#choose-the-build) with the WAV muxer and demuxer enabled on both sides, run the following from the Vive root. It rebuilds the `format-context` provider in the configured tree and compares the [public C client's](check.c) output against the stock library.

```sh
./dev consumer ffmpeg format-context --stock "$STOCK" --build "$CHECKED"
```

On agreement the client reports the number of matching observations. On a difference, the command saves a case identifying the first differing line or exit status. [Replay a saved case](../../../observations.md#replay-and-reduce) with the same builds. The [fault client](faults.c) separately exercises allocation refusals.
