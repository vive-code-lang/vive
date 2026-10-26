# Growing checked storage

`slots.reserve table count` enlarges sparse capacity, retaining the index and ownership of every resident and publishing the new slots vacant. `owner.grow data count` grows an initialized word sequence and zeroes the added words. A request within the existing capacity or length succeeds immediately. Native growth validates the requested byte size before reallocating. Failure preserves the old allocation, and the checker rejects both instructions while a read loan is active.

Run `CC=gcc python3 bench/storage-growth/check.py` from `core/`. It compares 27 reference/native cases, forces successful native reallocations to move, injects refusals and exercises overlapping occupancy flags under ASan/UBSan. The reference and theorem use the same array extension function. [Prefix and added-cell proofs](../../Vive/Values/IndexedBuffer.lean) · [Move-only storage witness](grow.vive)
