# Word hash-map facade controls

The planned Source facade binds Core word/word map initialization, length,
usable capacity, insertion and release. Insertion reports 1 for a new key and
0 for replacement. Refusal preserves the map and Source scalar arguments.
The actor checks those flags, length, usable capacity, unchanged caller values,
and allocation/refusal cleanup through five independent fixed histories.

[CASES.json](CASES.json) fixes outputs and allocator/free/live observations before
implementation. [ALLOCATION-RULES.md](ALLOCATION-RULES.md) derives exact 200/400-byte
requests and NULL free events from maintained Core/runtime layouts. The original
Reference interpreter and native observer are unchanged.

Actual current Source rejects map insertion at the constrained-family binding.
The planned bridge must use Core's own word-property checker and preserve every
unrelated method, conditional, nominal and fault-disposal requirement across
both direct catalogs and declaration JSON. These controls grant no permission
by themselves. No lookup payload, collision, iterator, generic nominal key,
performance or native proof is claimed.
