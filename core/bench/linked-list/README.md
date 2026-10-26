# Linked-list checks

Build the Core tools and run from `core/`.

```sh
CC=clang python3 bench/linked-list/check.py
CC=gcc python3 bench/linked-list/check.py --sanitize
CC=clang python3 bench/linked-list/check_custody.py
CC=gcc python3 bench/linked-list/check_custody.py --sanitize
```

The sequence oracle checks 37,219 edits across 122 histories. Each operation reports success or refusal, the removed or replaced value and the item at the cursor. Every history ends with the full forward and reverse order of both lists. The corpus includes every prefix of a mixed editing sequence, twelve random seeds, repeated growth, removal of every node, reuse, append and split.

The custody suite uses elements that require explicit settlement. All successful resizes relocate. Thirty-eight schedules track the original payload allocations through refused insert, split and append, retry with the same objects, visit closure and destruction. Python predicts each released allocation and the exact status/digest. The reference interpreter separately runs the same denial schedule. The checker also rejects dropping a list that contains unsettled resources and reusing a cursor while its value is held by a visit. [Public operations and costs](../../std/linked-list.md)
