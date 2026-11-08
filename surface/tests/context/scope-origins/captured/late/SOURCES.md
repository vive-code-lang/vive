# Known late-control worker sources

These source-only test fixtures extend exact f149 worker
`f96296d864d66c7a50ed77a59451a8fdb1533a64`. Each adds one intervention after the
loaded-module sample and before query 2. Removing that insertion recovers the
complete original pipeline byte for byte. All fifteen import nodes, ordinary
checking/custody, both queries, collection, final guards and exception handlers
remain unchanged. Root reviewed the source and independently checked AST, imports
and byte recovery; no worker has been imported or executed.

| Control | Known source | Bytes | Git blob |
| --- | --- | ---: | --- |
| N06 | [Source LF](worker_source_bytes.py) | 19,256 | `9758dc771fad17788fb6eacd1cd0cdb157d5be16` |
| N07 | [Import retarget](worker_import_retarget.py) | 22,800 | `8889adf55f486bfe8a4fab95a7a723018b033cb7` |
| N09 | [Module loader](worker_module_loader.py) | 16,290 | `197586c3a4d47df287192f0ac0c7bd2ca5b0a4ba` |
| N10 | [Single-owner model](worker_single_owner.py) | 16,345 | `5ff295f5002c89433eb5869daea81341eaa2a3c1` |

The fixed two mode roots, exact six-key request and original whole-Source bytes
are prerequisites. Filesystem mutations use owned canonical directory FDs,
no-follow regular files and exact byte/mode checks. A wrong prerequisite or
failed transition has a separate refusal reason; it cannot count as the intended
late guard. N06 appends one LF through its fixed single-link file descriptor,
checks the exact poststate and closes only its own FDs. No arbitrary request path
authorizes mutation.

The compiler39, policy2209, helpers091/369 and bootstrapba1 remain the historical
selections. These known files are **not installation approvals**. A later
[separate Root approval](APPROVALS.md) binds each complete43 source map. A fixed
recipe, identity, receiver and controller still precede encoding or execution. Unknown slots in the original
manual remain historical unmet gates; later approval records must name their
known source commits explicitly. Keep the full replies, limits and
[postconditions](POSTSTATES.md); no public context or native guarantee follows.

N07 retains both regular referents and exact initial/final entry sets. It creates
a fresh fixed B link while A still exists, then replaces only the selected alias
atomically. Directory device/inode/mode stay fixed; size/timestamps are not
predicted equal. Unexpected failure residue stays failed-attempt evidence; no
preexisting node is deleted.

N09 changes only the sampled model module's loader to None, preserving the
module object and filesystem. The original final installation guard supplies
the intended refusal.

N10 changes the actual ordinarily validated checked field from a two-member
frozenset to an empty tuple. Both membership and container type change; the
original checked-model snapshot supplies the refusal. No copied model,
prepared reference or type-only sibling is substituted.
