# Receive a variant with a record payload

The [client](consume.vive) uses the same types as the
[producers](../native-outcomes/replies.vive). Run these commands from
the repository root.

```sh
./vive run surface/tests/records/native-outcome-inputs/consume.vive --entry named_echo --inputs '{"tag":"Empty","payload":[]}'
python3 -m unittest surface.tests.component.test_native_record_outcome_inputs
```

The call returns the empty case. A malformed active field produces
`S_INPUT` even when the worker ignores its argument. The component
test replays the [twelve original cases](CASES.json). JSON has no
inactive padding. The test supplies extra fields in the two malformed
padding cases.

## Original qualification

The receipts and restrictions below apply to the earlier word-based interface.

Pure public functions can compose scalar/Bool, plain records and copyable
Result/named outcomes through the existing checked Core word ABI. A record-bearing
boundary uses one normalized plan for all parameter widths, starts and result
words. The selected API exposes `native_words` and factored `record_words`.

```sh
./surface/vive api surface/tests/records/native-outcome-inputs/source.vive \
  --entry combine
./surface/vive emit-core-export surface/tests/records/native-outcome-inputs/source.vive \
  --entry combine --output /tmp/vive-combine.vive
```

The exporter checks every complete incoming contract before the body, even an
unused argument: valid tag, active scalar/record leaves and zero inactive padding.
Unused malformed inputs fail; valid Err0 and all-zero Empty remain successes.
Ordinary snapshots/assignment and nominal/public type contracts remain. Use actual
generated value headers and check outer `ok`; pointer false retains caller
sentinels, while value-root false payload words are zero. No application C record
layout or standalone compound JSON protocol is added. Providers/resources/host/
views/private operations and nested outcomes in records remain excluded.

[The independent packet](CONTRACT.md) was frozen at `84caea52e` before code:
twelve literal valid/malformed histories, three static actors and a separate
same-API snapshot-route fault. The `combine` entry has parameter widths4/1/3,
starts0/4/5 and eight input words; its named result has six words.
Source checking/API retrieval passed before implementation, while all ten native
export attempts refused. The candidate now passes ten Source exports and ten
Core admissions, plus86 focused methods normal/-O. [Pre-integration native qualification](QUALIFIED.json) passes at `528ba8c2d`:
24Reference/48pointer/48generated-value observations for12 original histories.
Four refusal commands cover three static actors; one admitted same-API snapshot
fault is caught by the unchanged oracle. All84 command statuses match, runner/
supervisor exit0 and161 compiled imports remain unchanged. Nine owned ELF files
retired208,896 allocated bytes. Seven old selected APIs/fourteen Core products
remain exact before the incoming scaling changes.

Upstream `7a4d0e55c` is merged as `d0a868da9`. A separate replay at
`1f4112d80` with the rebuilt tools passes the same twelve histories:
24 Reference, 48 pointer and 48 generated-value observations; all 84 expected
command statuses and runner/supervisor exit 0. The reviewed import closure is
162 modules. Seven old APIs and fourteen explicit inline/shared Core products
also remain exact after integration. These are reused controls, not additional
independent histories. Nine owned ELF files retired 208,896 allocated bytes.

The raw harness leaves build provenance UNKNOWN. Separately recorded local
incremental Lake builds and matching executable hashes associate this replay
with the merged Core and publication fix; they do not attest a clean-room build
or native refinement. The full Source checkpoint passes2,034 methods, exit0; [separate350-member integrated raw
retention](../../../../docs/research/results/compiler-scaling-integration-linux.json) is verified. [Verified old-tool retention](../../../../docs/research/results/native-record-outcome-inputs-linux.json)
keeps the original 161-module history distinct. No timing, size, whole-agent or
complete deployment claim follows.
