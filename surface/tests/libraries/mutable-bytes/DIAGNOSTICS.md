# Authored Core control correction

The first Core baseline at full freeze7338a80d0 (original controls824a27062)
refused before any Reference/native observations. The original control and
`/tmp/vive-mutable-bytes-core-first-1113.log` remain retained. Core `move` takes
source then vacant destination. The authored controls had reversed the payload
transfers, attempting to read the vacant output. All thirteen such transfers
are mechanically corrected from `move payload result` (and other source names)
to `move result payload`, preserving each branch and actual provider payload.

This corrects the independent authored control, not the compiler. No manual
CASE, byte effect, output/domain expectation, provider or Source policy changes.
The integration owner reruns the baseline in a distinct attempt and keeps the
zero-observation first failure separately.
