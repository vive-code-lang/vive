# Inert case-operation vocabulary

These operations describe future test-data preparation, not recipe behavior.
Start every case from a fresh deep copy or exact fixture bytes. They never
import/execute members, invoke Git or learn expected values from a recipe.

JSON `path` values are JSON pointers. Empty path replaces the root. `set` replaces
or adds the exact addressed key; `remove` requires an existing key/index. `copy`
uses a deep copy of `from`, `append-copy` appends a deep copy to a list, and `swap`
exchanges the two exact list positions. `append` adds the literal supplied value.
Intentional Bool/float operands remain their stated JSON types; these fixture
values are not runtime observations. No numeric coercion is permitted.

External-object cases serialize changed parsed records only for an offered raw
response. Their expected refusal remains the fixed raw-byte binding. Raw-fixture
uses exact stored bytes; response-type changes only the Python container type.
The indentation and authored_sites provenance fixtures are already complete raw
counterexamples and must not be regenerated from a future recipe output.

Batch operations select the independently known record index. Header-field
replaces only the selected ASCII header field; header-extra adds its literal
before LF. Header-newline changes LF to the supplied bytes. Swap/remove/duplicate
record operations act on complete independent fixture frames. Header/payload
midpoints and terminator positions come from the fixture's fixed object lengths,
not a producer parser. XOR changes exactly one payload byte and preserves length.
Append/prepend/insert/remove use exact hex bytes. Check-instead-of-payload and the
reverse use the named complete fixture without interpreting it as a valid reply.

The future checker must report each planned row, fresh adjacent positives,
strict types and every effect guard. No actual tests are represented by this
packet. Root chooses implementation/internal parser names only after freezing
these independent inputs and answers.
