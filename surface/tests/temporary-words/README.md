# Call-local output words

This study concerns the retired Python emitter. It compared initializing scalar output slots at function entry with making them available only while calling a Core provider. The selected payload had to survive dropping the call-local slot. Current Lean Surface uses one storage policy for each call strategy. For a change in the current emitter, start with the provider and byte-window tests from the repository root after `./dev build`. [Library fixtures](../libraries/README.md) · [Test setup](../../TESTING.md)

```sh
python3 -m unittest surface.tests.component.test_library_calls \
  surface.tests.component.test_byte_window_outcomes
```

## Independent behavior

The study checked the selected payload, output sentinels on a trap, consumed argument restoration and finalizer order. Mutations removed the copy, drop, restoration or guard. An independent review found a slot-budget regression at `5dcdcdfe` when a caller ignored a payload. The repair kept ordinary storage for that case. [Lifetime contract](CONTRACT.md) · [Custody lemmas and assumptions](PROOF.md) · [Boundary reproducer](slot-budget/README.md) · [Repair receipts](../../../docs/research/results/output-slot-budget/)

## Measured limits

With the observation host linked, O2 text decreased from 4,553 to 4,505 bytes for a client replacing its primary error, and from 4,569 to 4,537 bytes for one preserving both errors. Both executable files were 21,680 bytes before and after. The four scalar fixture executables had identical O2 text and file sizes across policies. [Original measurements and observation counts](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/temporary-words/README.md#measured-limits)

## Reproduce

To inspect saved results, restore the research group and check the retained evidence. [Artifact access](../../../docs/artifacts/README.md)

```sh
python3 scripts/artifacts.py restore research
python3 -m unittest surface.tests.retained_evidence.test_temporary_word_evidence
```

To rerun the original experiment, use the receiver with a fresh output directory and the actual Core tool revision. It loads the historical Python compiler and caller from Git and records their revision separately. The slot-budget receiver selects the regression or repair via `--expect` and writes a separate `.replay.vive` for the current Core loader. [Receiver](check.py) · [Historical reproduction commands](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/temporary-words/README.md#reproduce) · [Recorded runs](../../../docs/research/results/temporary-words/)

## Compatibility and next work

The experiment changed slot placement within the emitter at paired draft 70 / contract 72. Its proof concerns scalar copy and drop placement under the stated assumptions. To investigate related optimizations, use the separate lazy-local and terminal-drop studies. [Original compatibility review](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/temporary-words/README.md#compatibility-and-next-work) · [Lazy locals](lazy-locals/README.md) · [Terminal drops](terminal-drops/README.md)
