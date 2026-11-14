# Bounded signed scalar packet (#412)

Independent scratch role; Root owns implementation/specs/integration. source.vive
and CASES.json are ready for a preimplementation freeze:20 literal histories,
with mathematical inputs/results and separately authored uint64 physical words.
No target/compiler run, Core build, production edit or Git/index/HEAD action.

Negative-bearing nominal intervals interpret their words as checked signed i64,
within[-9223372036854775808,9223372036854775807]. Nonnegative domains retain their
existing unsigned interpretation through18446744073709551615. Every add/sub/
dynamic unary-minus checks carrier overflow and its nominal intermediate before
a later operation. Contextual operands may be outside the nominal interval but
must fit the selected carrier. In Negative[-9,-2], literal2 on either side is
valid; U64MAX in that signed context is refused, never interpreted as -1.

A unary-literal -N is a negative literal, allowing the minimum carrier literal;
dynamic -x traps for that minimum. Signed ordering is mathematical; equality is
exact. Explicit conversions evaluate/guard their source first. Signed->unsigned
rejects negative values before the target guard; unsigned->signed rejects words
at least2^63 before the target guard. Target intervals remain nominal guards.
The Root sign-bias/overflow lowering design is consistent with these contracts.

Initial whole-program eligibility is pure scalar acyclic Source only whenever
any negative-bearing declaration exists, even unused. Records, outcomes,
resources, Core providers, hosts/views and count iteration remain excluded.
Signed multiply/divide/remainder/bitwise/shifts remain explicitly deferred.
No global numeric default, new C signed carrier or Core instruction is selected.

CLI exact JSON uses safe-number integers and canonical large positive/negative
decimal strings. Native/Core scalar input/output transport remains uint64 bits;
pointer failure preserves987654321, and existing value-root false payload is0.
CLIrun decodes the declared result domain; raw build observations remain physical
Core words. Bool CLI results are true/false, native results0/1. Native uint64
parameters must not be replaced with int64 parameters or signed-overflow C code.

Out-of-carrier semantic CLI inputs have no equivalent native expectation: a
native word9223372036854775808 interpreted as I means the minimum, not mathematical
+2^63. Likewise native U64MAX interpreted as U does not mean mathematical -1.
Separate CLI-input negatives preserve this distinction. The conversion histories
instead use valid typed source inputs, then require conversion traps.

Existing unsigned-only API/emission/caller bytes and existing contextual-literal
controls remain unchanged. New signed API endpoints infer interpretation; Root
selects no extra native carrier metadata. Public signed scalar calls and CLI/native
semantic observations still require actual Source->checked Core->Reference/native
qualification. This scratch packet supplies no runtime, native theorem, performance
or whole-agent claim.

Suggested eventual Conventional fixture subject:
`test(surface): freeze bounded signed scalar histories`.
