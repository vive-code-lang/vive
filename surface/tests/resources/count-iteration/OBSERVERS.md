# Literal observations and future receiver obligations

This describes observations to implement after this preregistration. It adds no
observer code. `preserved/observer.c` is an exact historical copy for protocol reference.
The original replay is retained by its immutable Git reference in PROVENANCE.json;
it is not copied as a launcher for this fixture location.

## Fixed public codec

The existing declaration is:

```vive
sum Report { Ok(Total), Read(Code), Cleanup(Code), Both(Code,Code), Open(Code) }
```

Its three public words are `[tag, primary, secondary]` in that order:

| Report | Words |
| --- | --- |
| Ok(v) | `[0,v,0]` |
| Read(e) | `[1,e,0]` |
| Cleanup(c) | `[2,c,0]` |
| Both(e,c) | `[3,e,c]` |
| Open(e) | `[4,e,0]` |

The codec comes from the literal declaration and the historical C observer,
not a new compiler's output. Expected JSON in this packet was constructed from
those literal Reports and hand-authored event/read/close counts; no Source,
Core, compiler or resource-model oracle produced expected answers. The manual
M1 API fingerprints were independently recounted with canonical sorted compact
JSON/SHA256 only. That recount is not language execution or semantic validation.

An ordinary Source-modeled trap publishes `ok:false`, no words and `fault:null`
through the existing callable wrapper. A real Core Fault or process error must
not be coerced into that result. On a native trap, the three caller output words
start `[91,92,93]` and must remain exactly those sentinels. On a returned Report,
all three words, including the unused zero secondary word, are checked. M1 has
one result word and uses sentinel `[91]`; its successful result is `[0]`.

## Native physical-file observation

The original C fixture reads actual bytes from `tmpfile()`. Its logical native
handle is1 for that one opened file. `raw_read` and `raw_close` must receive that
exact token while the same physical file is open. The handle is not a scripted
read counter. The byte seed, provider controls and caller output places are
initialized before the checked call. Inside that call, the open callback creates,
writes and positions the actual temporary file before publishing its handle.
All provider events occur inside the checked call.

The provider JSON fields retain their existing meanings:

| Field | Meaning |
| --- | --- |
| bytes | Exact real file contents; each packet row has at most three bytes |
| open_refused/open_code | Inject ordinary open refusal and its code; error0 is legitimate |
| read_error_at/read_code | Inject ordinary refusal on the numbered **read attempt**, including an observable endpoint read |
| close_refused/close_code | Close the physical file once, then report success or ordinary refusal |

EOF is an ordinary `read:err:0` event and counts as a read attempt. A refused read
also counts once. The close consumes the handle on both ordinary outcomes. No
retry of a consuming close is permitted because a payload later fails a range
guard. Open refusal creates no handle and performs no read or close.

Each row's `expected_native` retains the exact historical decoded Report/event
schema. The separate `observer_extension` is a literal contract for a future
stronger observer: acquisitions, read/close attempts, finalization count, live
state, same-file identity, and actual before/after output words. The historical
observer does not expose every extension field. A receiver must record those
facts from actual provider activity, not copy these expected fields into its
observation or infer them from the final Report. All current rows fit the old
three-byte/eight-event capacities; no enlarged provider is needed for the corpus.

B13 observes a malformed **selected ordinary** close error payload64: close
once, guard its Code, then trap without closing again. B16 first traps on the
bound conversion and invokes the existing trap-cleanup handler; that handler
discards its cleanup payload64, closes once, and does not recursively finalize.
Those are different policies with the same terminal count. P1 adds an invalid
open error64 with no acquired owner. P2/P3 move malformed success/error64 to a
body read after an admissible bound; the endpoint-only cases do not replace them.

## Separately scripted Reference

Reference uses the pinned Core provider's separately substituted raw leaves.
The historical model's opaque word tracks read position; it is not the physical
file identity and cannot establish native no-leak or same-file behavior. Preserve
the two labels in all reports. Expected Reference public words and ordinary
fault-null behavior are literal here. Events/counts can be added to a future
scripted trace observer only if measured independently; do not invent a trace
field by projecting the expected row or call it a physical observation.

Both emitters need actual Source checks, full/selected API comparisons, source
maps, generated Core admission and live provider binding. Qualify native C with
the exact declaring-module grants and independent real-file observations at O0,
O2 and a fatal sanitizer profile. A provider's metadata or a Source admission
does not grant Rust-host support for foreign leaves. Preserve first failures and
actual source/tool pins. Owned temporary native products should be retired after
their last consumers, with no shared toolchain/cache cleanup.

Reader rows attach the exact preserved provider; M1 materializes the exact root
`migration/provider/owned/library.vive` plus its explicitly reviewed
`../exit-policy-foreign.vive` dependency from `migration/setup-correction.json`. The M1 foreign grant belongs to that
declaring dependency. The owner/host refusal attaches the explicitly composed
`providers/reader-with-host.vive`; record a relative-import-only path rebase if
the packet is moved before freezing. That provider setup is charged even for
entries whose useful path performs no resource operation.
