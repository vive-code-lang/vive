# Call checked Core procedures

[The client](words.vive) imports [public Core procedures](library.vive).
Supply their live arguments in declaration order. In `match try` each arm
binds the fresh slots live on that exit. Convert a returned word to the
desired domain before using it.

## Run a caller

From the repository root after [building the compiler](../../README.md), run

```sh
./vive run surface/tests/libraries/words.vive --entry ordered --inputs 5 2
python3 -m unittest surface.tests.component.test_library_calls
```

The call returns `Ok(3)`. The provider declares its right operand first,
so the client passes `word(right), word(left)`. Reversing the inputs gives
`Err(0)`. Both cases are ordinary results. Inputs outside the caller’s
domain give `S_INPUT`. An invalid returned word refuses the call at the
conversion.

The component test replays the [176 original cases](oracle.py), twelve
singleton cases and 32 writeback cases with each of four providers.
It checks caller isolation even when the provider consumes its copy on
one or both exits. The earlier [Surface program](program.vive) and
[native replay](replay.py) belong to the original prototype interface.

## Choose a related fixture

| Behavior changed | Fixture |
| --- | --- |
| Reconstruct a missing payload from a singleton domain | [Singletons](singletons/README.md) |
| Scalar or slice element widths | [Octet projection](octet-projection/README.md) |
| Provider mutation or consumption of copied inputs | [Writeback](writeback/README.md) · [Consumed words](consumed-words/README.md) |
| Named alternatives, stored variants or finalization across a guard | [Multiple returned words](multi-output/README.md) · [Stored-variant reference and native check](variant-results/check.py) |
| Read bytes or words by index, or pass an input to an imported helper | [Bytes](byte-values/README.md) · [Words](word-spans/README.md) · [Byte imports](byte-module-dag/README.md) |
| Write, lend, or traverse a mutable buffer | [Mutable bytes](mutable-bytes/README.md) · [Stores](byte-stores/README.md) · [Reborrows](byte-reborrows/README.md) · [Traversal](scoped-byte-traversal/README.md) |
| Validate source text or parse a packet | [UTF-8](utf8/README.md) · [AV1](borrowed-bytes/av1/README.md) |

The historical [holdout runner](holdouts.py) adds symbol collisions, zero Bool/error values, Core faults and missing foreign grants. Its cases were written after implementation. Keep those observations separate from the original oracle when reporting a run. The [original bridge contract](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/libraries/README.md) describes the narrower initial profile.
