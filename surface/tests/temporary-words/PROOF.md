# Word placement preserves resource custody

[`WordCustody.lean`](WordCustody.lean) is an independent review contribution from
Mogball, checked against Core's actual `Vive.Values.Reference.Primitive` module.
It proves three bounded facts about copying a selected scalar and dropping its
temporary slot:

- `run_copy_drop`: the actual `runOp` sequence produces the stated frame and
  leaves memory unchanged when the source contains a word and slots differ.
- `resulting_frame`: with both indices in bounds, the source becomes vacant,
  the destination contains the selected word, and every other slot is unchanged.
- `preserves_nonwords`: when both touched slots originally contain words, every
  nonword value remains in exactly the same slot, in both directions.

The destination-word assumption matters: unchecked `set` alone does not prove
that an overwritten slot was not an owner. Likewise, bounds are required for
the stated destination contents. These lemmas do not prove that Python emission
always establishes those premises, that all generated branches are correct,
or that the C renderer/compiler preserves the reference model. Domain guards,
call admission, consumed inputs, caller restoration and native cleanup remain
separate obligations covered by the receiver suites. This proof concerns named
payload snapshots; an ignored guarded payload uses ordinary storage to avoid
shrinking the source budget.

Run with **Core's Lean 4.19 toolchain**, from `core/`:

```sh
lake env lean ../surface/tests/temporary-words/WordCustody.lean
```

All three axiom reports contain only `propext` and `Quot.sound`. This is separate
from the Lean 4.35 Turing-model project and does not change that project's
13-theorem footprint or claim end-to-end language correctness. No Core source
or shared language contract changes are needed for these primitive lemmas.
