# Host ranges at different address widths

Core checks whether several host views and writable word results can be used in one call. Two reads may share bytes. A writer must be disjoint from every other live view it overlaps in lifetime. The model uses half-open byte ranges. The native check caches an inclusive last address so an object can end at the highest address without constructing an unrepresentable one-past pointer.

The proofs now use a machine word of any positive width. An empty view opens at any address and uses reversed bounds. A nonempty view opens exactly when its start is nonzero and its mathematical end is at most the address-space size. The two inclusive comparisons on opened ranges agree with Core memory disjointness. For any number of arguments and results, the emitter's guard rows pair exactly the views that must be compatible. A physical word result also requires `8 < 2^w`, so the width can represent the byte count eight. At widths one through three, `wordAt` stores zero and the generic row theorem describes an empty descriptor. Both concrete targets satisfy the extra premise and their word results occupy eight bytes. The count-conversion lemma checks alignment and proves that a successfully converted word count has its mathematical byte length. [Generic proofs](../../../Vive/Values/ByteRanges/AddressWord.lean) · [Concrete export checks](../../../Vive/Values/ByteRanges/NativeWordBounds.lean) · [64-bit specialization](../../../Vive/Values/ByteRanges.lean)

The 64-bit specialization derives the existing opener and cached-overlap results from the width-generic proof. The separate 32-bit bridge uses actual UInt32 arithmetic. Neither bridge claims that a host-supplied pointer denotes a live allocation. The caller supplies live storage, properly aligned writable result words and the target ABI. The Lean statements cover the range predicates and their selection. C rendering, compiler behavior and pointer provenance remain separate obligations.

On the tested receiver, GCC 13 and Clang 18 each ran the production helpers on i386 and AMD64. Each of the four executables agreed with the concrete Lean evaluator and the mathematical interval oracle on 20,736 ordered pairs. In each run 7,744 pairs had two valid ranges and 2,546 intersected. This includes empty intervals, invalid null or wrapping ranges, touching intervals, the last representable byte and word counts either side of the conversion limit. The executables reported word alignment 4 on i386 and 8 on AMD64. Synthetic addresses were used only for integer arithmetic. The probe never dereferenced them. The complete Core audit checked 6,523 theorem declarations with the project's three allowed Lean axioms.

Run the normal library build from `core/`, then run the comparison at the host's address width. Use the matching native compiler and sysroot for a different target.

```sh
cc -std=c11 -O2 -Iruntime bench/optimizer/address-widths/native.c -o /tmp/vive-address-width
python3 bench/optimizer/address-widths/check.py 64 /tmp/vive-address-width
```

The independently developed FFmpeg i386 and AMD64 matrix exercised 2,638,962 layouts per width on its own source snapshot. Its signed-off width study supplied the aligned count-conversion argument used here. The FFmpeg team retained its proof, raw matrix and extractor at Git revision `21c01b9c` in the project handoff.
