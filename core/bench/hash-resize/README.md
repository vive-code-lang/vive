# Hash-table reserve and shrink

A map or set can reserve room for additional live entries, shrink to a lower bound, or shrink to fit. The capacity never falls below the number of live entries. A floor above the existing capacity leaves the table alone. Empty maps retain at least six entries of capacity and empty sets retain at least four. Rust allows a collection to keep spare room after shrinking. Vive returns a single error exit on overflow or allocation refusal. [Map](../../std/owned_hash_map.vive) · [Set](../../std/owned_hash_set.vive)

The map allocates its replacement before moving any bucket. It uses the resident's saved hash to find a vacant destination and moves the complete bucket. The set allocates both replacements before taking any key, then rebuilds its bucket directory while packing the surviving keys in their previous physical order. A set key must support structural hashing. A map can relocate a value that needs explicit settlement, and neither collection may resize while a shared root is live. [Refusal and custody cases](check.py) · [Stock comparison](stock.rs)

On the original candidate at `dc16e4c9`, GCC 13 and Clang 18 each passed the following cases under ASan and UBSan. The word cases compare public membership and capacity guarantees on Rust 1.88. The owning cases track each original allocation through resize, refusal and release. The proof covers five local facts about spare map capacity, set destinations, checked resident transfer, vacant transfer and packed order. [Reference proofs](Resize.lean) · [Native observer](audit.c)

| Per C compiler | Map | Set |
| --- | ---: | ---: |
| Rust word comparisons | 900 | 900 |
| Native word and owner histories | 1,415 | 1,504 |
| Reference histories | 33 | 40 |
| Original owner releases | 1,681 | 2,922 |
| Resize refusals | 104 | 124 |

Run `python3 bench/hash-resize/check.py --sanitize` from `core/` for these cases. The timing driver separately compares construction, reservation, hashing, relocation, observation and destruction in complete lifetimes. [Timing driver](measure.py) · [Checked operations](lifecycle.vive.in)
