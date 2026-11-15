# Pure copyable native input composition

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

Upstream `7a4d0e55c` arrived during this run. Its merge, deliberate local Core
build and affected requalification are pending; the old-tool pass does not qualify
those new compiler sources. [Verified126-member old-tool retention](../../../../docs/research/results/native-record-outcome-inputs-linux.json)
keeps that161-module history separate from the fresh integration gate. No native theorem, timing,
size, whole-agent or complete deployment claim follows.
