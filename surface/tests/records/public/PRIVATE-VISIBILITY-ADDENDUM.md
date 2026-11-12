# Private record public-signature diagnostic adoption

The original `surface/tests/records/CASES.json` remains unchanged, including
N06-public-record-input's historical S_UNSUPPORTED prediction under the original
private-only product profile. S-RECORD-002 now permits explicit public Source
record helper signatures only for closed public record types. The original Pair
is private, so its public signature remains rejected with S_VISIBILITY.

This is an adopted privacy diagnostic, not new admission or a numeric-oracle
change. The maintained scalar-record regression overlays that one expected code;
the public-record regression also verifies the original CASES code is preserved
and the unchanged Source still rejects. Other original refusals remain unchanged.
