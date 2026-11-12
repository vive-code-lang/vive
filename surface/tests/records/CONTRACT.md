# Proposed development slice: closed private scalar records

**Candidate only, not production syntax freeze.** This independent proposal adds
an agent-useful product value without resources, references or a new public ABI.
No compiler implementation was read and no compiler or tests were executed.
Root selects the slice before any implementation or full harness is authorized.

```vive
record Pair { left:Count; ready:Bool; }
copy(value:Pair)->Pair { return value; }
```

1. A private record is a closed nominal product of explicitly named numeric
   domains and Bool. Fields use declaration order. The candidate constructor
   `Pair(n,true)` takes exactly one matching value per field, evaluated once,
   left to right. Numeric guards preserve that order and stop later evaluation
   after a trap. No implicit conversion or structural equivalence is introduced.
2. Projection `pair.left` reads a scalar snapshot. Locals can construct, bind,
   copy and wholly reassign a record. Reassignment preserves the record's nominal
   type; saved values/projections remain unchanged. Individual fields cannot be
   assigned. There is no object identity or hidden alias visible in this slice.
3. Explicit private helper parameters/results may be records. Parameter passing
   and returned values are copyable snapshots: changing a parameter/local later
   cannot change its caller's record or an earlier copy. This is a semantic
   contract, not a requirement to materialize every copy in memory.
4. Count/field/record budgets use the existing compiler limits; the implementation
   must not silently impose a permanent three-field maximum. A separate four-field
   discriminator exercises declaration, projection and private helper transport.
5. The first slice is standalone. Existing imports retain their current behavior;
   record imports, public record declarations/transport, generic or nested records,
   field assignment, owners/loans/host values and methods/defaults remain excluded.
   A record is not an owning return. No lifetime or concurrency claim follows.

Proposed literals use ordinary public scalar `run(n:Wide,flag:Bool)->Wide`
with Wide=0..63 and Count=0..17. Its existing ABI remains two input words and
one vacant output word; false/trap leaves output sentinel 987654321 unchanged.
Private record transport is implementation-internal, not a public native ABI.
The existing four-input/four-word collection observer is deliberately not reused
for this unrelated scalar contract.

The primary Source copies a Pair, wholly reassigns the original, passes the saved
copy to an explicit private helper which reassigns its own parameter, and returns
that helper's saved record. Scalar output selects both fields. A small guard-order
variant adds a second potentially trapping argument; another literal uses four
fields. Eleven proposed histories cover normal snapshots, range boundaries,
first/second constructor guards, output nonpublication and four-field transport.

Pure scalar evaluation has no public side-effect transcript. The two failing
constructor guards must therefore retain a separate first-failing-site oracle
for a suitable checked Source/Core trace or diagnostic map. A native Boolean
failure plus an untouched output alone cannot establish which guard ran first.
Do not count it as constructor-order proof without that additional observation.

Six misuse recipes require refusal for an equal-shape different nominal,
constructor arity, duplicate field name, unknown projection, field assignment
and a public record boundary. They freeze refusal obligations before code;
new diagnostic spellings require Root's contract choice before exact-code tests.
The numeric values, first-guard predictions and sentinel expectations must not
be derived from the later compiler.

This product value reduces repetitive scalar helper parameters and explicit
return plumbing. No whole-agent minimum2x, native theorem, binary-size or speed
claim follows. Representation and optimisation remain separate decisions.

## Root selection before implementation

Root selected this development slice and the literals/eleven value oracles
without semantic changes. `CASES.json` appends the explicit diagnostic-code
adoption: S_TYPE for nominal/unknown projections; S_ARITY for constructor
arity; S_DUPLICATE for duplicate fields; S_UNSUPPORTED for field assignment
and public record boundaries. The earlier proposal status and unselected-code
notes remain historical. First-failing-guard qualification stays separate/open;
it does not block implementing this closed slice. No implementation was read
or executed to select these expectations.
