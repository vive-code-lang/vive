# Return only the declared values

[`TerminalWords.lean`](TerminalWords.lean) checks Core's actual `runOp`,
`restoreArgs` and `restoreParents` definitions. It combines Mogball's independent
caller-prefix result with a local proof of the actual word-drop primitive.

`run_word_drop` requires a live word at the selected index and proves that its
drop changes only that slot, leaving memory unchanged. `prefix_drop` requires
the index to be outside the formal prefix. `restore_formals` shows that a caller
reads only that prefix; `restored_caller` extends this to saved byte-view parent
restoration, assuming equal callee-frame lengths. `return_after_word_drop`
composes the prefix fact with that actual caller restoration. The complete
restored caller frame is equal, for arbitrary actual indices and saved parents.

The live-word premise prevents deleting a failing or owner-releasing operation.
The formal-prefix premise prevents dropping a returned value. The Python pass
must still establish those premises for every removed instruction; these lemmas
do not verify its text parser, source maps, whole control flow or C renderer.
They introduce no new source syntax or runtime proof dependency.

The callee's complete frame is deliberately **unequal**, observable through
`runOpaqueObserved`. Removing instructions also changes the fuel needed to
complete. The relation is about completed runs and declared-output/resource
observations; it does not promise equal raw frames, instruction traces, time or
finite-budget outcomes. Keep the negative boundary controls in the contract.

From `core/`, with its pinned Lean 4.19 toolchain:

```sh
lake env lean ../surface/tests/temporary-words/terminal-drops/TerminalWords.lean
```

The five public axiom reports use only `propext` and `Quot.sound`. No `sorry`,
custom axioms or native-decision shortcuts are used. The independent Lean 4.35
Turing-model project and its proof boundary are unchanged.
