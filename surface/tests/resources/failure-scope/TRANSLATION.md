# Failure cleanup: share joins, preserve observations

The qualified `b298066e` expansion duplicates the older owner's cleanup tree in
both outcomes of an inner finalizer. The first implementation intentionally used
ordinary nested matches. Its 945 native and 315 Reference observations are the
preservation control, not permission to delete guards or observable cleanup.

The next candidate keeps a private scalar error snapshot, executes each remaining
finalizer once in reverse acquisition order and joins its ordinary arms before
the next finalizer. Under `replace`, the error arm assigns the guarded new code;
under `keep`, it leaves the carried code unchanged. The final return uses that
snapshot. Each finalizer's input ends custody before either outcome, exactly as
in the original expansion.

All existing frozen histories and source refusals must pass unchanged through
both lowerings, actual Core admission, native O0/O2/fatal sanitizers and scripted
Reference. In particular, ignored Err(5) still traps before a continuation; the
older owner must then settle once through trap cleanup. No call, allocation
attempt, release, success consumption or ordinary/trap distinction may change.

Measure syntax nodes, generated Core lines/C bytes and fixture `.text` alongside
source/provider/context inventory. Equal ELF file length can hide different text
sizes because of alignment; this is neither a deployment-size nor timing result.
Keep the original receipts and both source pins. The candidate earns adoption
only after the actual preservation matrix; the normal loader remains closed.
