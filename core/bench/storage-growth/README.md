# Growing checked storage

`slots.reserve table count` enlarges sparse capacity, retaining the index and ownership of every resident and publishing the new slots vacant. `owner.grow data count` grows an initialized word sequence and zeroes the added words. A request within the existing capacity or length succeeds immediately. Native growth validates the requested byte size before reallocating. Failure preserves the old allocation, and the checker rejects both instructions while a read loan is active.

## Exercise relocation and refusal

From `core/` with the [Core tools](../README.md) built and GCC with ASan/UBSan installed, run

```sh
CC=gcc python3 bench/storage-growth/check.py
```

The [runner](check.py) forces successful native reallocations to move so it can check the original elements at their new address. It also injects refusals and exercises overlapping occupancy flags. Success reports 27 matching growth traces and an active-loan rejection. The reference implementation and theorem use the same array extension function. [Prefix and added-cell proofs](../../Vive/Core/IndexedBuffer.lean) · [Move-only storage witness](grow.vive) · [Contraction fixture](../buffer-shrink/README.md)
