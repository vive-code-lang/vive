# Unsigned big-endian fields

A caller vendors the import-free `std.be` module under its Source entry
directory. `Width` is 1–8, `Word` is the full unsigned 64-bit domain, and
`Error` is 0–1. The selected field begins at byte zero of the supplied view.
Callers can lend a window to choose an offset.

| Function | Successful result | Recoverable errors |
|---|---|---|
| `read(view input:Bytes,width:Width)->Result[Word,Error]` | Value of the leading width bytes, big-endian, leading zeros accepted | `Err(0)` for a short view |
| `write(edit output:Bytes,width:Width,value:Word)->Result[Width,Error]` | `Ok(width)` after storing exactly width bytes, including leading zero padding | `Err(0)` for a short view, then `Err(1)` if the word cannot fit |

The writer checks the view and value before any store. A refusal preserves all
bytes. A caller requesting width zero or nine, or an invalid half-open window,
traps before the operation and publishes no result. Keep that separate from
ordinary `Err(0)` which returns successfully with a zero error payload.

The [literal fields](cases.json) name independent bytes, values and boundary
outcomes. Exercise both Source modes, Reference and native O0/O3. The DefraDB
long-key policy retains responsibility for its marker, canonical width, signed
conversion and caller-owned vector. The FFmpeg consuming policy retains FORM
magic, declared-size and AIFF/AIFF-C tag validation. Both import the identical
standard source as explicit two-module projects.
