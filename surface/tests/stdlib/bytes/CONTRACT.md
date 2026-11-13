# The first maintained Surface byte module

Provide `std.bytes` as ordinary Source, not a compiler intrinsic or implicit
runtime. Its explicit `Count` domain is 0..18446744073709551615 and `Byte` is
0..255 under the current bounded Core word transport. Public functions:

- `fill(edit input:Bytes,value:Byte)->Count` replaces every byte and returns the
  selected input length. An empty input returns zero without stores.
- `reverse(edit input:Bytes)->Count` reverses the selected bytes and returns its
  length. Empty/singleton inputs preserve their bytes.

Clients may pass an existing call-local half-open window. Only its selected
bytes change; root endpoints are still checked before the call. A malformed
window or out-of-domain value traps with no new library writes and unpublished
outputs. Existing prior caller writes retain their independent non-rollback
semantics. Explicit edit access, canonical module domains and current two-module
Source admission remain required. Readonly inputs cannot acquire edit capability.

Use ordinary existing loops, snapshots, direct loads/stores and helper calls.
No new syntax, compiler hook, Core operation/provider/ABI or implicit dependency
is authorized. The module resolver remains confined to the entry directory.
Consumers explicitly vendor the exact `std/bytes.vive` source under that root;
there is no global package fallback, search path, network fetch or package manager.

Freeze client Source and sixteen independent literal answers before implementing
the module. Then run real normal two-module CLI/Core/Reference/native consumers,
both call routes and O0/O3, checking output publication, final bytes and canaries.
Retain the library source with the result and charge it in later cost comparisons.
These operations imply no performance, native theorem or whole-agent token gain.
