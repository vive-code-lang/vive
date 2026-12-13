# Copied returns from lexical resident loans

The [current vector example and tests](../resident-word-loans/README.md#borrow-copy-and-edit-a-vector-entry)
replay these histories with typed functions.

## Historical provider adapter

The search candidate returns `Found(index)` directly from the successful word
loan arm. The control copies into a temporary and returns after closure. Both
retain the exact public Search/find/get contracts and original callers.

[REUSE.json](REUSE.json) records eight exact original search histories, with zero
new primary inputs. The separate [guard cases](guard/CASES.json) add three new
histories: valid 7 selected, invalid 8 unselected, invalid 8 selected. Their fixed
expectations include published words or trap sentinels and allocation/free/live
observations. [INPUTS.json](INPUTS.json) binds Sources, the unchanged checked
producer, Reference observer and native observer before compiler execution.

`check.py` prepares by default. With `--execute`, it requires all ordinary O0/O2
cells in both cohorts before ASan+UBSan and retires its own completed ELF hosts.
[Qualification](QUALIFIED.md) identifies the actual source/tool revisions and
finite observations. Repeated modes and optimization levels are not new inputs.

Each copied return requires the actual typed return-site certificate and sole
original explicit retained-view parent. Evaluation, independent word snapshots
and selected guards precede resident and adapter closure; publication follows.
Conditional fallthrough retains normal cleanup. Local-owned/edit/pending parents
and escaping results remain excluded. `RawCertificates.lean` admits the real
candidate, then independently deletes or mismatches its generated certificates
and requires lowering to refuse. No generic borrow ABI or native proof follows.
