# One-span backpointer copy

Implement `copy(edit input:Bytes,back:Size,count:Size)->Size` in normal Surface,
where Size is the full unsigned 64-bit domain. The caller supplies a span that
starts at the history, the position at which copying begins, and a byte count.
With nonzero `back`, the required extent is `back + count`. An impossible
extent traps before writing or publishing any result. If `back` is zero, the
procedure returns zero immediately regardless of `count`. Otherwise it returns
the count, including zero when the starting position is valid.

Copy in increasing index order. For each `i` in the requested count, copy the
current byte at `i` to `back+i`. A long run reproduces the initial history
periodically. Bytes before the interval and bytes after it retain their original
values. A snapshot of all source bytes before writing would change the result
for an overlapping run.

Use three independent references for the stated scopes.

- The [original port receiver](https://github.com/vive-code-lang/vive/blob/c726ceaf3642c74742bd6357ca84a007c53e4e0a/ports/ffmpeg/avutil/backptr/check.c)
  at `c726ceaf3642c74742bd6357ca84a007c53e4e0a` supplies the established
  native grid. Distance 0 through 65, count 0 through 129, and trailing padding
  0 through 2 produce 25,740 valid cases. Initialize byte `i` to
  `(37*i + i/5 + back) mod 256` using integer division. Invoke the actual
  `av_memcpy_backptr` from pinned FFmpeg n8.1.1 for the expected entire buffer.
  Its pointer input is called only on the valid domain.
- Replay the original 25,155 one-byte-short checked calls (`back,count > 0`)
  and the two separate UINT64_MAX refusals for this entry. Both checked paths
  must trap, preserve the caller’s full backing and leave the output sentinel
  alone. The unrelated swap routines in the same receiver retain their own
  tests. Keep valid calls distinct from checked refusals.
- The [manual cases](CASES.json) spell out back distances one, two, three,
  and five, together with nonoverlap, empty counts and invalid/overflowing
  extents. Compare all of these through the existing optimized
  [local Core worker](backptr.vive) and both
  Source call modes with Reference and native O0/O3. Native tape guards sit
  outside the passed span; check them on every call.

Freeze these inputs and [public schema](API.json) before writing the Source.
Keep the direct Source independent of provider declarations. Preserve the
[upstream LGPL-2.1-or-later license](../../../../docs/third-party/ffmpeg-8.1.1/COPYING.LGPLv2.1)
and Fabrice Bellard's attribution as on the Core port. This is a kernel
qualification. No codec, runtime-speed or whole-agent result follows.
