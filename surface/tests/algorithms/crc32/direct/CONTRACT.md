# Provider-free CRC-32 composition

After direct Bytes projections, use Count(input.len) and Crc(input[i]) in a
separate Source-owned implementation of the existing reflected CRC policy.
Preserve the original public crc32_bytes module, Count/Crc domains, Reply
Err0/Ok1 and whole/window signatures. No Core provider is bound; selected API
contracts should remain exact. Keep the original provider-backed program intact.

Reuse exactly the original sixteen lawful/window histories and independent
zlib oracle numbers, with explicit Git pins. Empty successful checksum zero,
invalid windows and output sentinels remain distinct. The two separately scripted
provider refusals are inapplicable to a program without a provider; retain them
with the old program, never relabel or silently count them as new passes.

The new Source body may remove Size/Octet wrappers and one-byte provider-window
calls, using the existing literal polynomial, xor/right-shift loop and final xor.
This is a separately informed Source composition, not a new blind algorithm.
Incoming data stays read-only; helper windows retain actual checked cleanup.
No language/Core/ABI/default/edition or source-lock change is selected.

Qualify actual emitted Core admission and Reference/native O0/O3 in both routes,
with full tagged outputs and unchanged bytes. Check normal provider-free CLI/API/
context. Historical stdlib controls retain their producing tools and results;
no fresh Core performance/parity claim follows without its own matched run.
Do not rerun unrelated old refusal campaigns. Retire owned native outputs after
consumers and retain compact raw evidence at a stable checkpoint. Source/API
savings are diagnostic only; whole-agent2x and complete deployment gates stay open.
