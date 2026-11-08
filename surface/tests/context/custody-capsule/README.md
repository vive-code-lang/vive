# Independent capsule byte fixtures

These expected values were authored and sealed before the private codec source.
They are synthetic historical records, not transcripts of a producer execution.
The [contract](CONTRACT.md), [nine behavior groups](CASES.json),
[literal case plan](LITERAL-CASES.md) and [refusal recipes](REFUSALS.json) define
the independent gate. Codec and storage tests remain unrun at this checkpoint.

| Literal | Coverage | W bytes | R bytes | F bytes |
| --- | --- | ---: | ---: | ---: |
| M01 | Owner, requested alias, Unicode/CRLF, full interface metadata | 8,856 | 12,328 | 865 |
| M02 | Separate shadowed binding identities | 9,199 | 12,078 | 899 |
| M03 | Synthetic active-empty loop and arbitrary return-contract data | 8,467 | 11,225 | 876 |

[literals.json](literals.json) binds the nine exact files. R contains the complete
objects, observation, scope and presenter inputs. W supplies the exact companion;
F supplies the independently assembled compact arrays and scoped reference.
A test loader can reconstruct each input from those files without duplicating
their expanded JSON trees or calling the codec to invent expected output.
Preserve the byte fixtures; never rewrite them from implementation results.

Root's existing pure formatter and fact/header checks agree with all three sealed
baselines. That checks compatibility of the independent data, not the new codec,
Source admission, current freshness or execution history. The full-focus ceiling
is tested as a framing boundary unless a valid complete observation can reach it.
These sizes establish no whole-task token, latency or deployment improvement.
