# Direct byte stores on Darwin

The [26 frozen cases](CASES.json) passed on the M5 Max at `ccc80a9c4` through
the normal Source CLI in both call modes. Each mode ran 26 Core Reference
observations and 26 native calls at each of Apple Clang 21 O0 and O3. The
receiver checked all observed values and final bytes, including the externally
visible prefix when a later operation trapped.

Four separately authored cases test a write position that depends on the same
bytes the right-hand side modifies. The index expression reads byte zero.
The right-hand side writes 1 to byte zero, increments byte one and returns a
replacement word. The outer store then uses the index captured before those
effects.

| Initial bytes | Replacement | Outer result | Final bytes |
|---|---:|---|---|
| 2, 5, 9 | 44 | Published 1 | 1, 6, 44 |
| 3, 5, 9 | 44 | Bounds trap | 1, 6, 9 |
| 2, 5, 9 | 256 | Byte-width trap | 1, 6, 9 |
| 2, 255, 9 | 44 | RHS arithmetic trap | 1, 255, 9 |

Both call modes passed all four with the actual Reference executor and native
O0/O3. Each trap left the output sentinel untouched. The native receiver
checked two prefix and three suffix canaries around the complete mutable
backing. These eight Reference and sixteen native observations are separate
from the original 26 cases and their route replays. No runtime speed was measured.

The [Darwin release](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/byte-stores-darwin-20261113.tar.gz)
contains the four input/output expectations and their Source implementation,
the original frozen inputs, normal emitted programs and saved observations.

```sh
python3 scripts/artifacts.py restore byte-stores-darwin --from release
root=.research-cache/evidence/pattern-in-scope/byte-stores-darwin-20261113
python3 -O "$root/check_saved.py" "$root"
```
