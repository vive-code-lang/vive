# Reviewed diagnostic priority

The pre-implementation log `/tmp/vive-byte-modules-source-red-1112.stderr`
preserves the original nine-method harness failure. Frozen CASES N13 predicts
S_UNSUPPORTED for loading the exact imported CRC program under CONTROL.
That program contains byte-window expressions. Existing CONTROL parsing rejects
those first with S_SYNTAX, before the count/profile admission check. The reviewed
regression adopts S_SYNTAX for this exact Source; the original prediction and
Source are retained unchanged. No parser or profile admission is widened.

The separate post-review `informed/raw-no-window.vive` removes window syntax
from a small unrelated count/view profile control. It expects the existing
S_UNSUPPORTED normal-profile fence and is not an original module/runtime row.
It introduces no numeric oracle or native qualification claim.

Original declaration authority tests use actual Graph-parsed groups; Linked
rechecks compare partitions with current declaration tables and aliases. These
checks do not authenticate arbitrary fabricated Python objects or claim that
a freely truncated group list carries cryptographic provenance.
