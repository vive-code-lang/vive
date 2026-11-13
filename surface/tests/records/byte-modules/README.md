# A header crosses library boundaries as a value

This is the pre-implementation #398 fixture. The ordinary current frontend
rejects source.vive with S_VIEW; no runtime or component suite is included.
The [contract](CONTRACT.md) freezes prospective Source-only record/Bytes module
composition and preserves existing authority, nominality and ABI boundaries.

The entry root shares [defining types](types.vive) and [value-only policy](policy.vive)
with [capture helpers](capture.vive). Header, Frame and Small all originate in the
same defining module. The record-valued inspect path uses exact vendored
[std.le](std/le.vive), with explicit nominal conversions; [VENDOR.json](VENDOR.json)
pins its Git revision and bytes. The valid unused private Spare record is a
specified admission, while all declarations remain checked.

[CASES.json](CASES.json) preserves the standalone packet's 24 normal rows exactly,
including all eight scalar entry names and effects. These are reused expectations,
not new numerical holdouts. Public record helpers remain Source-only/native
S_ENTRY; a nested-layout or native record ABI extension is outside this fixture.

At unmodified base ca1fe0752, actual root check exits 2/S_VIEW. The value-only
policy and exact std.le each check at exit 0; all five files parse using the
existing parser with imports and byte-view syntax enabled. No syntax corrections
were needed. This does not admit or type-check the whole byte/record graph past
its current capability boundary. [BASELINE.json](BASELINE.json) records the
commands, actual exits, fixed base and validation limits; raw receipts are in
`/tmp/vive-record-byte-modules-398-1113` pending Root retention.
