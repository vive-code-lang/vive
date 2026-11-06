# Five additive boundary histories

These informed manual controls follow the separate contract review. The original
34 histories and five templates remain unchanged. No expected result comes from
compiler output; Source/Core/Reference/native execution is unrun.

| Case | Offered input | keep / replace | Causal distinction |
| --- | --- | --- | --- |
| A01 | assign(1) | Err0 / Err9 | Complete assignment RHS propagation retains the primary error before assignment. |
| A02 | via_worker(1,5,7) | Trap / Trap | Worker narrows before reading; its owning caller cleans once and discards malformed trap-cleanup Code64. |
| A03 | endpoint(7) | Trap / Trap | A valid public Byte is dynamically narrowed to Count after acquiring the owner, before body entry. |
| A04 | capture(3) | Ok10 / Ok10 | Assigning the endpoint's Source local to zero cannot shorten the captured three reads. |
| A05 | run(3) | Ok3 / Ok3 | An owner-free count helper and its marked caller coexist in the checked graph. |

[matrix.json](matrix.json) fixes complete provider controls, public words,
sentinels, event order and physical identity requirements. Missing actual fields
cannot be filled from this expected data. A02 references the original worker
template rather than editing or duplicating it. Campaign multiplication does
not create more independent histories.

The [three unused-marker refusals](refusals.json) are static neighbors, not
runtime observations. They have no later owner use that could hide marker
erasure behind an unknown-name error. Count zero and an unused helper remain
checked. The current blanket `S_SCOPE` baseline is separate from the proposed
marker-location diagnostic, with absent products and maps.

Typed native transport, direct selected-payload controls, real Core/Reference/
native output, normal tools and declaring-module grants remain prerequisites.
These cases introduce no acquisition inside active loops, new mapper syntax,
count-tail sharing, async/SSH connector, performance or token result.
