# Slice cloning and repetition

`slice_to_vec` and `vector_extend_from_slice` reserve a destination and return a cursor anchored to the source slice. Each visit loans an original. The caller supplies its independently constructed clone or cancels the visit. The caller can recover the partially filled vector on interruption. For copyable elements, [`vector_from_slice`](../../std/owned-vector.md#copy-a-typed-slice) checks the length times the copy count before allocating. The [word client](words.vive) compares a count supplied at runtime with a single copy.

The [owner client](owners.vive) cancels the pending slot on refusal. It
drops the original storage before reading the clones. The [mandatory
client](held.vive) keeps the first original lent while settling every
clone through its [defining module](duty.vive).

The Rust 1.88 cases include 186 actual clone panics. During native replay, 654 completed owner clones had distinct allocations, 399 visits were cancelled, and the observer recorded 6,796 original releases. The mandatory-value fixture has 188 allocation histories and four rejected clients, including cross-source use and substitution of a reference for an owned value. [Rust and native histories](check.py) · [Mandatory clones](held_check.py)

On the `943f4c94` issuer at 65,536 owners, a full deep clone took 16,320,891 instructions inside the collection loop versus 16,648,407 for Clang++. Both arms reserve destination capacity before this region. A single direct copy of 65,536 words took 852,327 instructions versus 524,727. The word region includes destination allocation. [Instruction counts](results/clang-clone.tsv)

From `core`, run `lake build vive nativeC loopPlans referenceCases` and select Rust 1.88 with `RUSTC`. Set `CC` to a C compiler with its sanitizer runtime. The instruction comparison selects each worker from the manifest issued with the generated C. Use fresh output directories. The instruction comparison also needs Clang 18, Clang++ 18 and Valgrind.

```sh
out=$(mktemp -d)
python3 bench/slice-clone/check.py "$out/core" "$PWD"
python3 bench/slice-clone/held_check.py "$out/held" "$PWD"
python3 bench/slice-clone/measure.py "$PWD" "$out/cost"
```
