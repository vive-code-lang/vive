# Readonly resident while scans

The [current vector example and tests](../resident-word-loans/README.md#borrow-copy-and-edit-a-vector-entry)
replay these histories with typed functions.

## Historical provider adapter

The Source pair scans one original readonly view parent, accumulating copied
values and reporting an ordinary refusal prefix. The caller later replaces,
reads and drains the parent. Each resident arm closes before the next loop step.

[CASES.json](CASES.json) contains eight new independently specified histories,
including zero iterations with an unexecuted guard, repeated reads, prefix
refusal and a third-iteration trap. [INPUTS.json](INPUTS.json) fixes Source and
unchanged provider/Reference/observer dependencies before permission changes.
[Qualification](QUALIFIED.md) retains actual stages and the initial copied-control
literal-argument failure, separately repaired by scalar input isolation.
Header/nested/count/edit/local-owner loops and escaping residents remain outside
the original while qualification; later profiles have their own receipts.
