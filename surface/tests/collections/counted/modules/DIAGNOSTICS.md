# Reviewed diagnostic precedence addendum — November 12, 2026

Root approved this after first runs; it is not part of the original pre-code
oracle. Original e82 Sources/CASES and ad7f harness remain unchanged/preserved.

N01's altered Ok arm continues and Err arm returns, so the following guard is
unreachable. Current rejection is S_UNSUPPORTED at bag.vive22:9, token if.
The earlier forecast asked for continuing-edge custody first. Changing compiler
traversal only to satisfy that forecast would perturb established diagnostics.

N03's scalar caller already owns numbers when calling fill. Because fill is
transitively acquiring, that call is rejected first: S_RESOURCE at
source.vive13:19, token b.fill. The original forecast targeted the inner construct.

The maintained test now checks those exact earlier refusals. Two separately
labeled additive controls isolate the original safety obligations: remove only
N01's unreachable guard and require the original continue custody diagnostic;
load N03's defining bag as entry and require the original construct-in-loop
rejection. Their original code/message/token/location expectations are retained.
No invalid program became admitted, no semantic/value/API oracle changed, and no
new source capability is justified by this diagnostic amendment.

Root retained red/green failures under /tmp/vive-count-opaque-1112/. This author
read no implementation source and ran no compiler/tests. AST parsing only.

# Source-map assertion correction — November 12, 2026

The original independent harness ffac677 expected absolute source paths under
its temporary directory. Root's pre-implementation run failed that assertion on
the already admitted explicit-while P02 control, in both call strategies.

Established module maps use logical graph-relative names. The existing
surface/tests/component/test_modules.py:90 requires exactly entry.vive/units.vive;
Graph records origins with path.relative_to(root).as_posix() and context docs
also describe relative sources. This correction checks exact relative bag.vive
and source.vive names and membership in the literal input set, instead of an
absolute temporary-directory parent. Core line ranges and Source coordinate
checks remain. All semantic/value/API/refusal oracles and frozen Sources are
unchanged. Original harness and first Root failures remain retained.

No new implementation source was read. The corrected suite remains unrun by
this author; Root runs it against the current candidate.

The first correction 67d4e577 introduced a harness NameError: the new input
membership assertion referenced files while fixture(...) was passed inline.
Root retained that failed run in green.stderr. The next correction binds the
same fixture result to files once per row and passes files to checked(...).
All assertions and original input/expected data remain unchanged. AST parsing
passed; this author did not run Source tests or inspect implementation code.
