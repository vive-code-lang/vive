# Proposal: irrefutable copyable record bindings

Recommend **`(left,ready) := expression;`**, with **`(only,) := expression;`**
for a one-field record. Select one form initially; do not implement all three.

| Candidate | Benefit | Cost |
| --- | --- | --- |
| `left,ready := expression;` | Least punctuation | A one-field trailing comma changes an ordinary binding into destructuring without an opening pattern marker |
| `(left,ready) := expression;` | One clear pattern grammar; familiar one-field `(only,)`; no repeated type | Two grouping characters for multi-field patterns |
| `Pair(left,ready) := expression;` | Explicit outer nominal; natural one-field form | Repeats a type already known from RHS; imported patterns also repeat its qualifier |

The parenthesized form spends little punctuation to keep one-field and multi-field
binding recognizable and consistent. It removes repeated projections and record
type names. This is a development convention; token/agent success gains remain
unmeasured. Constructor-shaped nominal patterns can remain a later option when
an explicit outer-type assertion is useful, rather than mandatory repetition.

```vive
(left,ready) := sh.make(n,flag);
(child,bonus) := sh.wrap(pair);
(left_again,_) := child;
(only,) := one_field_record;
```

- RHS must already have one exact, closed copyable record type. Evaluate it once,
  completely, before publishing any new binding. A trap publishes no bindings;
  discarded fields cannot erase guards. Field order is declaration order, not
  the spelling of bound names. There is no refutable match or `else` arm.
- Each bound value is a scalar/child-record snapshot with the field's exact
  canonical nominal type. Later whole-record/local reassignment cannot change
  it. This opens fields; it never implicitly converts one record nominal into
  another. Child record bindings retain their nominal identity.
- Binding arity equals field arity. `(only)` is not destructuring; `(only,)` is.
  Ordinary `name := record_expression;` keeps its existing whole-value meaning.
  At least one field is bound/discarded in this first grammar.
- `_` discards only copyable fields, counts toward arity and may repeat without
  declaring a name. All other names follow existing duplicate/redeclaration and
  lexical scope rules. New bindings are unavailable inside their own RHS.
- Names are ordinary inferred local snapshots; this adds no field assignment,
  inference from field shape, public record ABI or owner/outcome/loan/host fields.
  An unresolved private RHS cannot choose a record merely from pattern arity.
  Existing outcome `Ok(...) ... else` rules stay unchanged.

After Root chooses syntax, freeze small rewrites of the existing scalar/nested/
public record Sources and explicitly reuse their numeric/trap/sentinel histories.
Independent controls should cover declaration order, wrong arity, duplicate names
versus repeated `_`, out-of-scope names, scalar/nonrecord RHS, child nominal
mismatch, and snapshots surviving enclosing reassignment. Proposed codes follow
existing conventions: S_ARITY, S_DUPLICATE, S_NAME, S_TYPE; profile exclusions
remain explicit, with exact syntax diagnostics selected by Root.

RHS-once is an operational contract, **not established by pure value equality**.
Current pure-record helpers lack an independent observable call counter. Keep an
actual effect/provider actor observation separate before claiming runtime call
counts. The initial fixtures can establish values/traps/publication only; emitted
text or native return values alone must not be reported as call-count proof.

Proposal only: no literals/harness or implementation before Root selects syntax.
No compiler reads/research/execution, builds, shared writes or commits.
