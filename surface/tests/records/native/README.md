# Pass a plain record to Vive

The [client](products.vive) imports public products from
[the model](model.vive). JSON uses their declared field names. Try the
following commands from the repository root.

```sh
./vive run surface/tests/records/native/products.vive --entry flip --inputs '{"ready":true,"left":17}'
python3 -m unittest surface.tests.component.test_native_records
```

The result keeps `left` at 17 and changes `ready` to false. The
component test reconstructs the 17 original [cases](CASES.json) using
their [logical layout](LAYOUT.json). Invalid input fields fail binding.
Out-of-domain computed fields refuse during the call.

## Original qualification

The receipts and restrictions below apply to the earlier word-based interface.

Independent packet:17 manual histories over eight pure callable entries, logical
leaf paths/types, nominal/privacy refusals, exact full-u64 data and distinct
pointer/value-root failure contracts. Fields flatten in declaration order depth
first; Bool and singleton domains keep one word. C transport is not an application
record struct. Root reviewed the consumer plan to distinguish authored pointer
ABI tests from actual generated value-root headers.

[Contract](CONTRACT.md), [logical layout](LAYOUT.json), [cases](CASES.json),
[caller intent](CONSUMER.md), [misuse](MISUSE.json), [historical adoption](ADOPTION.json).
JSON case formatting is compact with identical parsed values to the independent
original. No Source/Core/native acceptance is claimed by this freeze. Record the
actual old S_ENTRY refusal before changing production. Standalone JSON, outcomes
carrying records, resources/providers/views and private record exposure stay out.

Implementation `80d75bd3a` admits all eight entries through both emitters; all16
Core checks pass. Selected APIs expose factored native_words parameter intervals
and physical formals, plus shared record_words offsets against logical records.
Both emitters allocate from that same plan.120 record-focused methods pass
normal/-O,34 export/build methods and81 units pass. Two development libraries
and their actual generated-header C consumers pass four original flip rows and
a separate reused flip/scalar control. These are development checks at a dirty
compiler tree, not the full committed qualification. The full independent gate now passes at `948344a7d`; see below.

Migration: eligible plain-record APIs replace surface_only with native_words and
record_words. Refresh stored record API fingerprints. Scalar-only API/emission
bytes remain unchanged; the Core-generated C header remains authoritative.

## Independent native qualification

[Receiver](check.py) `df4d5dff0` passes at fixed revision `948344a7d`, with
runner and supervisor exit0. [Compact receipt](QUALIFICATION.json) records226
commands:217 exit0, eight expected Source refusals exit2 and one deliberately
faulted native consumer exit1. Original17 histories produce34 Reference,
68 pointer and68 generated-header value-root native observations. The four
separately informed order/lower-bound histories produce8/16/16. Repeated emitters,
optimization levels and calling forms are not additional independent histories.

Eight pointer null/alias observations,14 historical library assertions and three
mixed-record/scalar reused calls pass separately. An admitted nested-child
selector fault keeps the exact API and is detected by the unchanged Reference
and native oracle. All161 compiled project Lean import identities remain unchanged;
prebuilt Core executable build provenance remains unknown. The C compiler and
native renderer remain trusted. [Verified release retention](../../../../docs/research/results/native-record-linux.json)
has299 members and passes exact download, restore and saved inspection.38 owned ELF outputs
were retired, recovering679,936 allocated bytes. No timing, complete-deployment,
application-record C layout, native correctness theorem or whole-agent gain follows.
