# Shared readonly byte-root workers candidate

This unimplemented packet selects one incoming `view input:Bytes` shared by two
pure Source read helpers, scalar indices, one child, foreground and immediate
await. The parent returns2*foreground+background+Value(Tiny(guard)) under the
existing Result[Value,Launch0] contract. Public logical inputs are Bytes/n/m/guard;
the existing C entry carrier is pointer+length+three scalar words. Generated
signatures and capture transport remain to review. No Source/Core execution ran.

Eight manual histories give Ok50 and same-index Ok60, then six joined traps:
empty root, foreground/child/both out-of-bounds, byte255 parent sum765 overflow,
and tail Tiny3 failure. All byte arrays are expected unchanged. Read255 itself
is valid;2*255=510 fits Value, but adding the other255 exceeds511 after join.
A separate actual EAGAIN control returns Launch0 and leaves the input unchanged.

Core's worker-shared-bytes.vive source demonstrates the intended immutable bytes
slot sharing. It is not a fresh execution or proof of this Source connector.
Repeated scalar values still require fresh scalar capture places. Preserve the
existing readonly lifetime/access contract through join; no mutable/stored/escaping
view, windows, provider/owner/host capability, multiple byte roots or extra task graph.

Native prefix/suffix canaries and launch/reader/join counts remain PROSPECTIVE;
no observer ran and public words/unchanged bytes do not establish those events.
Review empty pointer/length handling, byte guards, closed reader operations and
joined failure paths before admission. No new task ABI, storage-copy policy,
synchronization policy, performance/token gain, general concurrency or native proof.
