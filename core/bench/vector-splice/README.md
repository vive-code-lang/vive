# Bounded vector splice

`vector_splice<T>` replaces a checked half-open interval with the elements of a second owning vector. Its handle yields removed elements from either end, reports how many remain and keeps the original vector inaccessible for the lifetime of the edit. Invalid bounds or refused growth return both original vectors in order. Growth happens before the first move. A caller can finish an empty handle or close early when the element has an implicit disposer. Elements that require explicit settlement must be consumed. Rust accepts any replacement iterator. This operation accepts a finite vector and takes its ownership.

The implementation maintains a single drain. At an interior cut, a donor large enough to hold all removed elements can exchange its prefix directly with the original vector. The iterator then walks the displaced elements in the donor. For a suffix, an insertion, or a smaller donor, the iterator drains the selected original interval and installs the replacements when it closes. Equal-length interior edits leave the surviving tail in place.

In [the mandatory owner probe](owners.vive), `visit` takes the
splice, reports each yielded cell, then settles the unread cells if the
first finish refuses. The [early close probe](auto_close.vive) instead
uses disposable owners. The [word client](measure.vive) marks only
opening, traversal and finish for counting.

The original native suite on `6cf62fbd` and public compiler `a2a2968b` matched Rust 1.88 in 1,715 histories, with 20,349 original heap owners and 735 invalid intervals. All 623 forced growth refusals preserved both input vectors and their original owner identities. The suite also exercised 28 setup refusals and 116 reference-interpreter cases. The release and fatal ASan/UBSan executables matched. On a partially consumed handle, Rust and Vive released original IDs in the order `2, 3, 4, 103, 102, 101, 1`. Both the checker and the C exporter reject implicit disposal of a mandatory element and abandonment of an open splice.

The instruction counts below cover opening the splice, folding every removed word and finishing. Inputs contained 65,536 words. Setup and the final-vector fold were outside the region. All 18 output digests matched Rust across the 4,096- and 65,536-word runs. These are Callgrind guest instructions.

| Edit | Vive | Rust 1.88 |
| --- | ---: | ---: |
| Replace one at front or middle | 242 | 194 |
| Replace one at back | 253 | 176 |
| Remove 16,384 in the middle, insert one | 1,136,919 | 376,995 |
| Replace one in the middle with 16,384 | 749,206 | 189,011 |
| Replace the interior 32,768 with 32,768 | 569,554 | 491,686 |
| Insert 16,384 in the middle | 650,890 | 188,995 |
| Remove the last 16,384 | 71,819 | 114,748 |
| Replace the whole vector | 332,134 | 503,975 |

The first implementation rotated the untouched tail twice and used 852,179 instructions for a one-word middle replacement. A two-drain experiment reduced that to 191, but took 213,053 for the suffix removal. The selected single drain retains constant work on the one-word replacement and recovers the cheaper suffix path. Unequal interior edits still move the surviving tail.

[Checked implementation](../../std/vector_splice.vive) · [Rust and allocation-refusal replay](check.py) · [Counted region and controls](profile.py)

## Check owner transfer across the splice

The fixture checks the owners returned by the drain and the order of survivors after closing it. From `core/`, follow the [collection setup](../collections/README.md#check-the-operation) and run the probe.

```sh
lake env python3 bench/vector-splice/check.py "$PWD" "$(mktemp -d)/vector-splice"
```
