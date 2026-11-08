# Fixed current-parser installation recipe

The [recipe source](installation.py) selects only the complete external approval
at `3137b7300`. It authenticates that exact raw object before parsing it or looking
at offered profile data. There is no variant, approval path or revision parameter
in a worker request. Old recipes remain unchanged.

`approved(root)` reads the fixed record and one ordered metadata batch: all 43
members plus the bootstrap, checking their complete Git IDs, blob types and sizes.
No member body is read in this path. `verify_offered_profile` then checks every
key, value, type, row and ordering against the complete four-field projection.
Returned dictionaries are fresh; no caller mutation changes future expectations.

The separately authorized future `capture` reuses that approval and adds one
full payload batch. It checks exact headers, byte counts, Git blob hashes, LF
delimiters and the empty tail before any Base64 or filesystem write. Payloads
need not be line-oriented; the independent inert fixture includes LF, NUL and
header-looking bytes. Git specifies the ordered format in its
[primary batch-output documentation](https://git-scm.com/docs/git-cat-file#_batch_output).

The [independent pre-code cases](recipe-controls/README.md) retain all 116 ordinary
refusals, separate batch and process controls, and copy-isolation expectations.
The checker is authored independently without viewing the recipe; its source
selection remains a later gate. At this source checkpoint the recipe is unrun.
Known code grants no metadata pass, profile identity, encoding or worker launch.

The two metadata/three capture subprocess shapes are source predictions, not a
timing result. Complete-record provenance remains required even when a different
Git address resolves to identical bytes and yields the same profile projection.
Both language specifications remain compatible: no grammar, Core ABI, runtime
default, public custody/editor contract or whole-agent cost result changes here.
