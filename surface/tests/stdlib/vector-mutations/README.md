# Indexed word-vector mutations

Three ordinary Source aliases bind existing checked Core insert, remove and
swap_remove operations. Insert preserves order and permits the live end; remove
preserves remaining order; swap_remove moves the last resident into the gap.
Fresh removal outputs and exact singleton outcomes retain the existing mapper.

Twelve independent literal histories cover insertion positions, ordered and
swapped contents, empty/end/MAX-index refusal and refused allocation growth.
The application passes index and item directly with their exact std nominals.
It checks the index against an independently selected literal and the item
against a separate caller input after the operation, and publishes the item.
This exercises Source value snapshots across Core index edits/item consumption.

The original C observer remains unchanged, recording real raw outputs and
allocation/free callbacks. Only growth is used. Case expectations are frozen
before execution; INPUTS.json pins Core/runtime/Reference/observer separately
from the new Source library. No compiler/Core/ABI permission changes, generic
owning elements, replacement API, sanitizer or performance claim is included.
