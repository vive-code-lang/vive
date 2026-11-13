# A header crosses library boundaries as a value

This is the bounded #398 Source-only record/byte module profile. The original
pre-implementation frontend refused S_VIEW; that baseline remains retained.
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

## Qualified module route

At producing base `cfc60d6e8` plus captured compiler/tests and prebuilt Core tools,
the first actual runtime exits 0/report passes: **133 commands** (131 zero and two
intentional native S_ENTRY refusals), **48 Reference / 96 native observations**
across both normal modes and GCC O0/O3. Sixteen normal products receive real Core
admission. Complete results, final bytes, canaries and trap sentinels match the
unchanged standalone answers. These are **24 reused module-route histories**,
not new numerical/effect holdouts. The value-only rewrite and root-side byte write
are explicitly separated in the contract; no internal-call-count claim follows.

All 32 owned executables retired: 510,880 logical / 532,480 allocated bytes.
No Rust outputs or fresh-Core build. All-Source byte graph admission changes only
Source checks; scalar ABI, Source-only record native refusal, field/layout budgets
and checked byte frames remain. Paired D153/C164 generation/check pass without
Core source/operation/ABI/review-lock changes.

**55 focused methods pass normal/-O; 81 units pass.** Original and actual Linked
record partitions, unused declarations, public closure, nominal mismatch,
cross-module nested-layout refusal, graph corruption and carrier/prototype
exclusions remain checked. Two original Source assertions first failed because
this additive rule deliberately admits them: imported standalone record helpers
and a valid unused private record leaf. [Explicit adoptions](ADOPTION.json)
preserve their original references and classification; frozen earlier packets
remain unchanged. Invalid borrowed record fields and prototypes still refuse.

```sh
python3 surface/tests/records/byte-modules/runtime.py /tmp/vive-record-modules \
  --head "$(git rev-parse HEAD)"
```

Use unused output with stable HEAD/compiler/fixtures/tools. Raw runtime:
`/tmp/vive-record-byte-modules-runtime-398-1113`; checks use
`/tmp/vive-record-byte-modules-398-*`, and original fixture baseline receipts use
`/tmp/vive-record-byte-modules-398-1113`. Immutable retention is pending.
No native/cross-module nested-record ABI, owner/view field, provider/forwarding,
resource/host/Words, package search, constructor first-failure proof or whole-agent
cost/performance grant follows. The independent ICO adoption/cost study remains
separate from these reused values.
