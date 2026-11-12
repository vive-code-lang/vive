# Public copyable records for Surface modules

The [contract](CONTRACT.md) and [literal packet](CASES.json) are frozen before
implementation. Root adopts closed public fields, canonical nominal identities,
imported constructors/read projections and explicit Source-only record helper
signatures. Selected record APIs use ordered `records` tables and transitive
public field domains; selected scalar APIs omit body-only record dependencies.
Native record entry selection rejects S_ENTRY; scalar wrapper ABI is unchanged.

Five existing scalar histories are explicit reuse. Private domain/child exposure
and private helper access reject S_VISIBILITY; equal-shape foreign records reject
S_TYPE. The earlier private-Pair public-input case remains rejected, with explicit
S_UNSUPPORTED→S_VISIBILITY adoption; preserve its old CASES. Input freeze `aa2e5fbd3` precedes implementation. Seven Source methods pass.
Actual Core/Reference/native scalar-wrapper replay passes10 Reference/20 native
observations across both call strategies and O0/O2, all explicitly reused. No public/native record ABI, resource/outcome/host/loan/generic
field, mutable projection or efficiency/proof claim is introduced.


Selected record APIs close ordered field/domain contracts and mark record helpers
`surface_only`; both native emitters reject the four record helper entries.
Private exposure/access and equal-layout foreign nominal controls remain refused.
The [diagnostic addendum](PRIVATE-VISIBILITY-ADDENDUM.md) preserves the original
private-record CASES and its deliberate privacy diagnostic adoption.

[Informed expression controls](informed/README.md) separately pass direct/nested
public helper-result and grouped-local projections, including4 Reference/8 native
reused observations. The original literals/five histories remain unchanged.
A private fixture path was mechanically repointed on integration; no semantic
oracle changed. Sixty-six focused methods pass in each Python mode, plus77 unit
methods. Paired draft114/contract125 passes. No Core code/build/ABI/source-lock
change; no minimum2x, size/speed or native theorem follows.

```sh
.venv/bin/python -B -m unittest surface.tests.component.test_public_records
.venv/bin/python -B surface/tests/records/runtime.py /tmp/vive-public-records \
  --lake /path/to/lake --packet surface/tests/records/public
```
