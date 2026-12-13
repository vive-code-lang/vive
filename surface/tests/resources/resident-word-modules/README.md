# Module-private resident word wrappers

The [current vector example and tests](../resident-word-loans/README.md#borrow-copy-and-edit-a-vector-entry)
replay these histories with typed functions.

## Historical provider adapter

The defining vector module keeps its resident role and Core producer private.
The public fixture helper borrows a view parent and returns copied scalar words
after closing the resident arm. The importing caller retains its owner and
performs later mutation and finalization. The cap-selected guard is test-only.

[REUSE.json](REUSE.json) pins eight exact original lifetime histories, with zero
new inputs. [INPUTS.json](INPUTS.json) fixes both Source treatments, Core provider,
Reference and physical observer. [Qualification](QUALIFIED.md) records actual
Core modes, cross-call guard cleanup, native outputs and sanitizer results.
No public borrowed ABI or general lifetime/performance theorem follows.
