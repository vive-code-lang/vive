# Copied indexed deque reads

The [typed client and commands](../deque/README.md) exercise the same eight
histories against the current `std.owned_deque` provider.

## Draft qualification

`std.deque.get(view deq, index)` returns a copied word or ordinary empty/refusal.
Its private resident role binds the actual checked `deque_get<word>` producer.
No reference or resource carrier crosses the public result boundary.

The paired controls copy after the arm or return directly from the certified
arm. Both use the same actual producer, original Reference/native observers and
eight exact original deque case objects. The new caller checks first/last reads,
empty/end/maximum-index refusal, wrapped/grown/refused-growth rings, replacement
with 99 followed by readback/restoration, and the saved value after parent
mutation. It then requires the original drain/allocation/free/live tuples.

These eight input histories are reused, with zero new independent cases or
intermediate output corpus. Source assertions do not create new input counts.
[INPUTS.json](INPUTS.json) binds Sources, production bytes and observers;
[REUSE.json](REUSE.json) preserves original case provenance.

`check.py` prepares by default and executes only with `--execute`. Its ordinary
O0/O2 cells precede sanitizers; completed owned ELF hosts are retired. The
[qualification](QUALIFIED.md) records actual results and limits. Existing loan
and Core contracts suffice; no compiler, Core machine or native ABI change is
introduced, and no general borrowed ABI or native lifetime theorem is claimed.
