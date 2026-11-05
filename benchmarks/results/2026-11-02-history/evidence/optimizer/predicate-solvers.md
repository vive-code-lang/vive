# Checked byte-predicate solver instructions

The directly compressed classifier reduced JSON whitespace classification
from 586,382 to 23,086 guest instructions per solve. On a stored-document
padding scan, it used 4,726 instructions against 336,491 for scalar
enumeration. Both returned the same byte classes and source exits.

| Source operation | Policies in order | Marginal guest instructions per complete solve batch |
| --- | --- | ---: |
| JSON whitespace, classifier | Scalar, expanded intervals, directly compressed intervals | 586,382 / 283,679 / 23,086 |
| Stored-document padding, classifier | Scalar, expanded intervals, directly compressed intervals | 336,491 / 267,775 / 4,726 |
| JSON digit scan, projected key | Eager enumeration, one region | 359,223 / 85,478 |
| Periodic mask, projected key | Eager enumeration, one region | 448,051 / 784,099 |
| JSON digit scan, cutoff issuer | Eager enumeration, one region, nine-change cutoff | 359,390 / 85,777 / 87,259 |
| Periodic mask, cutoff issuer | Eager enumeration, one region, nine-change cutoff | 446,103 / 787,053 / 45,456 |
| All 18 cutoff-boundary queries | Eager enumeration, one region, nine-change cutoff | 12,116,626 / 1,293,243 / 1,032,234 |

The periodic mask would create too many runs for the emitter to use. The
cutoff detects that after nine changes. On the admitted JSON digit scan,
the cutoff adds 1,482 instructions over region classification. These
rows preserve both outcomes on the same original compiler revision.

We built the native Lean clients from their recorded sources and reissued
72 classifier, 48 region and 84 cutoff windows on an Intel Xeon Platinum
8573C with Lean 4.19.0, Clang 18 and Valgrind 3.22. The source, query,
class or admission witness and accumulated score matched in every row.
The complete guest instruction count matched in 128 of 204 rows. The
remaining differences were at most 0.054% and came from mimalloc and
libc memory copying. Every named solver function had the same exclusive
instruction count in all 204 comparisons.

The complete source-built classifier, region and cutoff runs took
242.3, 206.2 and 186.7 seconds respectively. A single checked process can
compare each policy at one and two repetitions for the ordinary command.
Those prepared commands took 4.53, 3.65 and 2.22 seconds, including
process startup and reading the counters.
The three historical actors share the production inputs at `ecc84913b5`.
The whole-compiler study measures how those roots export. Its process
startup, checking, rendering and emission lie outside the named solve
window here.

[Study commands and source roles](../../../../studies/core/predicate_solver/README.md) ·
[Original and fresh instructions, witnesses and function deltas](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/optimizer/predicate-solvers.json.gz) ·
[Whole-compiler export comparisons](../../../../studies/core/scoped_copy_observers/README.md)
