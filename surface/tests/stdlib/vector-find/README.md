# Source-written vector search

std.vector.find is an ordinary readonly Source helper over len/get/while. Search
returns the first matching Found(Count), Missing or distinct ReadRefused. No Core
algorithm, compiler permission, calling convention or count-loop gate changes.

Eight independent literal histories cover empty and reserved-empty vectors,
first/last matches, duplicate-first, absence, an actual stored UINT64_MAX key,
and later push/pop after an early match. The application checks pre/post length,
reads the actual matched value, validates every pop/order and finally releases
the vector. Full-word values use equality; no hash/sum overflow is hidden.

The existing C observer is referenced unchanged. It records raw outputs,
allocation requests and real free callbacks. One MAX-word case is finite value
coverage; it does not exercise maximum extents or allocation exhaustion.

Sources, manual cases and origin hashes are frozen before execution. Native and
Reference observations must match literal values under both call modes/O0/O2.
ReadRefused with normal checked providers is unexecuted. Qualified results and
exact source/tool pins belong in QUALIFIED.md; no performance or proof follows.
