# Structured word result arities

**Historical plan frozen at `fc514362`; no new normal admission.** The numeric
matrix now passes at its separate [qualification pin](README.md). The admitted
wrong-translation gate remains pending. The expectations below retain their
original scope and planned counts.

The earlier experiment
executes a three-word success and empty refusal. Its other zero-to-three field
pairs have declaration-plan checks only. Complete those execution gaps before
proposing a normal structured-word or borrowed-byte connector. Preserve the
older evidence and its source pins.

## Observable contract

Each alternative of a closed `Ok`/`Err` sum has zero to three scalar fields.
Core success selects `Ok`; ordinary refusal selects `Err`. Surface tag numbers
follow the sum's declared alternative order, independently of that boolean.
Within an exit, fields follow Core's formal declaration order. Input names,
rather than their position in that declaration, bind the source arguments.

Every selected payload satisfies its exact Surface domain, including fields
ignored by the caller. All inactive source output words are zero. A scalar
trap publishes no host output and preserves distinct output sentinels. A
zero-field alternative publishes its tag and padding; it invents no singleton
payload. A formal may be produced on both ordinary exits, with a different
Surface domain on each alternative. Input words remain caller value snapshots
even if the provider consumes or changes its private formals.

## Frozen matrix

[cases.json](cases.json) contains literal observations, independent of generated
Surface/Core or native output. Its numeric payload domains are disjoint:
success fields cover 0–9, 10–19 and 20–29; error fields cover 30–39, 40–49 and
50–59. Boundary selection uses seed zero or one. Corruption codes select a
field and return its upper bound plus one. Unselected provider fields are
poisoned and discarded, not observed as active source payloads.

| Axis | Cases |
| --- | --- |
| Exit arity | All 16 `Ok 0..3` / `Err 0..3` pairs |
| Physical output layout | Separate interleaved exit fields; shared output formals for the nine pairs where both alternatives have payloads |
| Surface tag assignment | `Err, Ok` and `Ok, Err` |
| Surface consumer | Return the complete outcome; ignore the complete outcome and return the caller’s original seed |
| Storage/calls | Ordinary, temporary and lazy locals, each inline and shared |
| Values | Each exit's lower/upper boundaries, every selected invalid field, irrelevant corruption, invalid entry values and full-range input |
| Native modes | Clang `-O0`, `-O2` and fatal ASan/UBSan |

This gives 25 physical shapes, 50 source modules and 600 emitted source
consumers. Add 50 independent manual Core controls. These are planned counts;
none is a passing runtime result until the actual receiver completes.

The native observer receives runtime words and checks nonpublication using
distinct sentinels. It embeds no expected answers. Manual Core controls tag the
two exits explicitly, check entry/active domains, copy inputs and pad results.
They must execute against the same frozen literals as the Surface programs.

The Reference runner may batch files through the existing public checker and
Reference API. Compare selected batch replies with the existing one-file
`surface/tests/results/Reference.lean` route before accepting it. Every generated
program also passes the actual public Core CLI and C export. Batching may remove
test-process startup, never admission, observations or independent expectations.

## Gates

1. Commit this plan and literal corpus before implementing the new receiver.
   Audit known witness vectors and complete coverage independently of a compiler.
2. Produce providers, source consumers and separate manual controls. Core must
   admit their declarations; normal Surface must still reject the new prototype.
   Retain unchanged old scalar/Result and internal three-word controls.
3. Execute all matrix cells through actual Core, independent Reference and
   native modes. Preserve the full source, APIs, maps, commands and observations.
4. Admit deliberate wrong tag selection, field selection and missing guards
   through Core, and detect them against the unchanged literal oracle. Include
   empty alternatives and both-exit physical slots, not only the older 3/0 case.
5. Retain complete reports and corruption tests. Then decide the next bounded
   admission contract; this numeric matrix alone does not qualify Bool fields,
   arbitrary views/resources, provider-aware editing or normal byte admission.

No runtime speed, complete deployment, proof, universal syntax or whole-agent
minimum 2× claim follows from passing this finite test matrix. Core and paired
specs need no implementation change for this qualification work.
