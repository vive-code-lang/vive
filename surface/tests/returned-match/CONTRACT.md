# Return a match value

The [function](candidate.vive) returns the value from the selected arm.
The [control](control.vive) uses a statement match and returns explicitly
from each arm. In both functions, selecting `Ok` skips the failing division
or subtraction in the other arm.

The [six histories](CASES.json) also select the error arm with a zero
payload. Mode zero returns 10. The other modes refuse with checked arithmetic.
The [combined replay](../match-return-arms/CONTRACT.md) checks results in
Reference and caller output and sentinels in native C.

[Read the matching rules](../../SYNTAX.md#get-a-value-from-a-match).
The [draft sources and qualification](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/returned-match)
record the earlier syntax, source locations, and proposal.
