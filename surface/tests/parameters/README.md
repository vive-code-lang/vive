# Private copyable outcome parameters

This corpus was frozen in `3d04356` before implementation. It covers private, explicitly
typed parameters containing an existing scalar-payload `Result` or named outcome.
A call copies the complete tag and payload before entering the callee; assigning
the parameter cannot mutate the caller's value. Scalar domains and nominal
outcome identity remain exact. Constructors receive the declared parameter's
closed context; no new inference or implicit lifting is introduced.

The finite oracle covers a reusable read/finalizer policy with four ordinary
outcomes, error zero and both error orders; local parameter replacement; nested
calls with contextual constructors; named outcomes with zero, one or two
payloads; scalar overflow inside the callee; and nullary named inputs returning
Bool false. The values are specified independently of the compiler. Both
inlining and shared calls must run through actual Core/reference/native paths.

Public outcome parameters, Core-library outcome parameters, nested/owning
payloads, generic calls and inferred outcome parameters remain outside this
slice. The public word-only entry contract does not change. This is a foundation
for reusable ordinary policy functions, not automatic resource finalization or
a universal cleanup-error wrapper.

`replay.py` exercises all 176 frozen cases under both strategies through Core
admission, reference execution, C emission and native O0/O2/sanitizers. Two
admitted Core mutations swap the outcome arguments and alias the callee's
parameter to its caller; the independent expectations detect both changes.
`738ffa6` corrects one new diagnostic expectation to the existing `S_TYPE`
refusal without changing accepted programs or the value oracle.

`holdouts.py` adds later cases for mixed argument widths, repeated actuals,
helper-local `?` returns, and six standalone System clients. These cases were
written after implementation and are kept distinct from the frozen matrix.

`owned.vive` factors the existing owner client into a checked-value helper and
an ordinary error-combination helper. Run the existing owner replay with
`--binding direct --outcome-helpers`: it retains the original thirteen-case
oracle, including a trap inside the helper while the owner is live, exactly one
finalization, error zero and both error causes. The resource finalizer still
consumes explicitly before `join`; private value parameters transfer no custody.

```sh
python3 surface/tests/parameters/replay.py --lake /path/to/lake --cc clang \
  --artifacts /tmp/vive-parameters --report /tmp/vive-parameters.json
python3 surface/tests/parameters/holdouts.py --lake /path/to/lake --cc gcc \
  --artifacts /tmp/vive-parameter-holdouts --report /tmp/vive-parameter-holdouts.json
python3 surface/tests/resources/owned/replay.py --binding direct --outcome-helpers \
  --lake /path/to/lake --cc clang --artifacts /tmp/vive-parameter-owners \
  --report /tmp/vive-parameter-owners.json
```

These are finite behavior checks, not a native-correctness proof or token-gate
pass. Retain the explicit owner-policy client and count helper/setup cost when
comparing authoring forms.
