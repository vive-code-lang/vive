# R1 representation-role addendum

Preregistered, separately authored admission cohort. All four candidate/while pairs are
**unparsed, untyped and unrun**. No Source admission, provider admission,
Reference/native result, token count or size/performance claim is recorded.
The completed original 69-history/36-refusal packet and separate preheader
6-history/6-refusal proposal remain unchanged.

Root's narrow initial R1 choice excludes explicit CoreTarget instances used in
resource roles, including a target that selects an ordinary nongeneric Reader.
It retains existing admission for ordinary scalar-only CoreTarget prototypes.
This is a bounded composition decision; it does not withdraw the existing
explicit collection-instance profile outside count/resource composition.

| Case | Concrete selection | Intended R1 result |
| --- | --- | --- |
| X1 | `finalize(take reader:Reader)` explicitly targets the actual `close_reader`, with no type arguments | `S_RESOURCE`, initial resource-instance scope exclusion |
| X2 | Reader uses its ordinary terminal; an unused scalar-only prototype explicitly selects authored `scalar_probe` | Source admission, after real provider/while prerequisites |
| X3 | `release` selects real `vector_drop[word]`; `Vector<T>` aliases `buffer<T>` | `S_RESOURCE`, initial resource-instance scope exclusion |
| X4 | `finish` selects real `deque_drop[word]`; physical nominal is `Deque<word>` | `S_RESOURCE`, initial resource-instance scope exclusion |

These Sources deliberately acquire no owner. Eligibility must inspect every
declaration, including unused terminals and scalar prototypes, without inventing
an acquisition requirement. Resource role follows checked resource/owner
metadata and binding; lexical names such as Reader, Numbers or Queue confer no
authority. A blanket rejection of every explicit target would wrongly refuse
X2. Conversely, permitting every selected opaque/generic/buffer representation
would enlarge R1 beyond the locked scope.

## Exact providers and prerequisite order

`cases.json` records old scalar-only count refusals, intended R1 statuses,
separate unrun while prerequisites and provider/source pins. First admit/check
the real provider and existing while control; only then use its corresponding
candidate as evidence about the new R1 gate. A bogus provider, mismatched target,
wrong type argument or syntax failure is not the intended R1 refusal.

- X1 uses exact Reader provider bytes from
  `06aa8304156b8ad72d89c4e811441ad3e972fe1d`,
  `surface/tests/resources/loops/provider.vive`.
- X2 preserves that exact prefix and appends only the authored text in
  `providers/scalar-append.vive.inc`. `scalar_probe` is public, monomorphic and
  word-only. Its ordinary input remains live on both declared exits; the fresh
  result word is present on both exits. Its body returns success. The complete
  declaration still needs actual provider admission and Source binding, even
  though the prototype is unused. No synthetic declaration receipt substitutes
  for those checks.
- X3 preserves the public vector Source at
  `525d256600479f09bb41b2b527cafcc4966aa1c6` and the actual std provider at
  `0e10d74fad9868d0a910bfa7f7fd34a0c08e8610`.
- X4 preserves the public deque Source at
  `449e6c1fcab7ea62aac4f9816c71b056620b2e60` and its actual std provider at the
  same `0e10d74fa` boundary. `Deque<word>` is a closed generic nominal, distinct
  from X3's buffer selection.

The Core std providers are retained by immutable Git references, without duplicate
flat copies. Their relative imports require the original pinned location and
complete closure. The minimal unused while Sources
are newly authored prerequisites, not copies of the larger historical client
receipts. No historical receipt is relabeled as a new result.

A typed private prototype uses `= close_reader;` or
`= vector_drop[word];`. The separate `core.target(...)` forwarding form is not
the syntax for this typed target declaration.

## Deferred boundaries

Anchored, paired, host-owned, constructible, finite-domain and explicit owning
transition families require separate real-provider cohorts before expansion.
R2 remains closed. Neither a proof of selected representation nor a correct
terminal header alone opens those profiles.

`STATIC-REVIEW.json` records only JSON/file/source-provenance bookkeeping,
without importing or invoking any language compiler. The Git commit introducing this cohort freezes its sources and predictions.
The earlier base and acquirer cohorts retain their own identity.
