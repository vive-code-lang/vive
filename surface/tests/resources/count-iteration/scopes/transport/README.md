# Typed two-word Result transport

`result.c` adapts the existing REPORT observer's three inputs/three outputs to
an actual Source entry with one, two or three inputs and **two** result places.
`VIVE_R2_INPUT_WORDS` selects the exact C declaration; there are no function-pointer
casts. Verify each generated Source declaration independently before linking.

Every actual result pointer is forwarded directly. On success only the observer's
third padding word is set to zero; on false it stays untouched. Unused input
words must be zero. Invalid padding aborts as a driver setup error, never a
modeled language trap. The control driver disables core dumps before that test.

The test uses four controlled callee behaviors, each input width and O0/O2/fatal
ASan+UBSan: successful publication, false without writes, **false with a bad
write**, and **true with a missing write**. The latter two deliberately violate
an application's publication contract. The adapter must expose those bad bytes,
not stage or fill the real results and make a later language test falsely pass.
Distinct input words check ordering and one callee entry. Nine invalid-padding
calls must refuse before entry. These are transport observations, not Source,
Core, resource, physical FILE or application behavior results.

After committing the producer, run with a fresh ignored directory and full pin:

```sh
python3 surface/tests/resources/count-iteration/scopes/transport/check.py \
  --source-revision FULL_COMMITTED_REVISION --artifacts .local/r2-transport-01
```

The atomic receipt preserves the first failure and every argv/raw stream.
HEAD and fixture bytes stay fixed during the run. All nine owned direct-C
outputs retire after their last consumers; no Cargo cache or Core rebuild is
involved. The complete receipt at Source `d9cefe1b9` passes all 36 observations,
nine padding refusals and nine retirements. No Source/Core client was executed.

For application calls, retain all three raw observer words and sentinels even
when presenting the two real Result fields. Lease event projection may rename
only the known open/read/close prefixes, preserving suffixes/order and the raw
stream. Do not fill missing actual identity or lifecycle fields from expected
data. Direct Done1 and foreign-grant/provider checks are separate prerequisites.
