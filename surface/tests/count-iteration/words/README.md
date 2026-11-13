# Counted readonly word spans

`for i in 0..end` now composes with ordinary readonly Words reads and checked
Source helper windows. Each function has at most one explicit view root.
The count is captured once; every reached load and conversion keeps its guard.
An endpoint larger than the span can return early safely or trap on a later read.

The [contract](CONTRACT.md) and [twenty literal histories](CASES.json) were frozen
at `b6f0386d77c3693bccb376527536efb592316309` before the compiler changed.
The first runtime completed at that base plus captured compiler/fixture contents:
98 commands, all exit 0; 40 Reference and 80 native observations, inline/shared
and GCC O0/O3. Input backing remains unchanged and traps preserve the scalar
output sentinel. All 28 native executables were retired (439,920 logical /
458,752 allocated bytes). This used captured prebuilt Core tools, not a rebuild
or clean-implementation-commit qualification.

Two earlier refusal actors are [explicitly adopted](ADOPTION.json). The first
focused run failed on the harness's implicit profile and public-loader versus
Linked API inventory comparison; those harness mistakes were corrected. The
first broader run failed on those two intended admission changes. Preserve the
original logs; later passes do not erase them.

Original parsed groups and actual reconstructed Linked inventories are checked,
including unused declarations, metadata, modes and rooted graph constraints.
Source/refusal regressions cover missing authority, poisoned partitions, hidden
records, prototypes, carriers, mutation modes, multiple roots and induction
binding rules. Providers, forwarding, resources, host, records, mixed Bytes and
stored/escaping word spans remain excluded from this composition. Existing
word-window and full-word count qualifications retain their own pins and limits.

```sh
python3 -m unittest surface.tests.component.test_count_words -v
python3 surface/tests/count-iteration/words/runtime.py /tmp/vive-word-counts --head "$(git rev-parse HEAD)"
```

The runtime checks exact HEAD, captured inputs/compiler and Core executable
identities throughout. It copies its inputs and saves every subprocess receipt.
Run only while those paths and HEAD are stable. No Rust build, Core source/ABI
change, span-length inference, arbitrary full-range loop execution, native
correctness theorem or whole-agent efficiency result follows. Raw first-run
receipts currently live at `/tmp/vive-count-words-runtime-399`; verified release
retention is a separate next step.
