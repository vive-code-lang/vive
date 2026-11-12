# Contextual operation constants must contribute actual bounds

This is a correction of S-NUMERIC-001, not a new numeric mode. The operation
constant exception remains: literals can be operands without independently being
stored values of their contextual nominal domain. A literal U in Small0..10
therefore cannot be bounded by10 for physical overflow-check elimination.

For each arithmetic operand, conservatively bound both its declared runtime
values and any actual compile-time integer constant. Include literal values on
either side. Preserve operand evaluation, target-domain guards and intermediate
failures. A larger operation constant alone is not a reason to reject a valid
zero product. Keep existing guards/bytes for expressions whose constants already
fit their declared upper bounds; no unrelated optimization is needed.

The manual ten-case regression packet is separately informed after the new
full-word model. Preserve the actual pre-fix success0 observations for add1 and
product2 as defects, never as expected behavior. Validate actual Source/Core/
Reference/native O0/O3, both lowerers, selected APIs and output activity. Existing
full-word, division, narrow and exact-wire tests stay unchanged. No Core/ABI/
syntax/default/count/capacity or native theorem change is selected.
