# Sized AV1 OBU header in Surface

Implement the sized-header policy in a self-contained Surface program. Use the
same public module and selected `header` and `window` contracts as the
[historical client](../../libraries/borrowed-bytes/av1/program.vive).
The algorithm reads an exact readonly Bytes root. It has no provider to supply
the header policy. The other diagnostic wrappers and their injected provider
responses stay with the historical client.

A valid header has a clear forbidden bit and a set size bit. An extension flag
puts the first size byte at offset two, otherwise it is at offset one. Decode
at most eight seven-bit little-endian groups. The eighth contributes its low
bits even when its continuation bit is set. Reject a missing required byte and
a total declared span above 2,147,483,647. The span includes the bytes through
the size field and the declared payload, which may extend beyond the supplied
buffer. The low header bit and the extension byte's contents do not reject a
header. The kind is bits 3 through 6 of the first byte.

The callable result is the named sum `Header { Err, Ok(Span,Payload,Kind) }`.
A malformed header succeeds with `[0,0,0,0]`. A valid header publishes
`[1,span,payload,kind]`. The window uses the established checked half-open
endpoints and relative header positions. An invalid window traps and preserves
all four caller output sentinels. All entries preserve the whole backing,
including bytes outside a selected window.

## Reused expectations

Read the unchanged [binary tape and manual case guide](../../libraries/borrowed-bytes/av1/README.md)
at this checkout. Git revision `6525548284e74d50c94cb022e4916998243f02a0`
records the current paths and bytes of both inputs. The tape supplies 4,381
observations across 1,886 distinct bodies. It includes 1,574 valid and 2,807
refused headers. In 1,142 successes the declared span exceeds the available
bytes. The separate [manual cases](../../libraries/borrowed-bytes/av1/header-cases.json)
add 24 literal headers (16 valid, eight refused) and 12 windows (three valid
headers, four tagged refusals, five traps). Preserve those groups and existing
answers. Source routes and native optimization levels replay the same inputs.

The [header control](../../libraries/borrowed-bytes/av1/costs/control.vive)
and [window control](../../libraries/borrowed-bytes/av1/window-control.vive)
wrap the existing FFmpeg Core kernel. Compare them with inline/shared Source,
Core Reference and Apple Clang O0/O3. Exercise the normal Source checker,
selected APIs and dependency context. The expected selected schemas are in
[APIS.json](APIS.json). Record the canonical fingerprints emitted by the normal
tools and compare the selected schemas with those of the existing client.

The ported policy retains the FFmpeg Core kernel's
[LGPL-2.1-or-later terms](../../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1).
Keep the notice on the Source implementation and include the upstream license
with raw evidence. Root project tooling retains its own license. This slice
makes no claim for a complete FFmpeg packet, distribution size, timing, new
language admission or native proof.
