# Vive Surface specification

Value functions and typed procedures in Vive source modules.

<!-- edition:start -->
> **Paired edition 0.1-draft.491 / contract 503.** The [CPU profiles](../../docs/spec/CPU.md) identify the implemented interfaces. The review covers interface source at `7918dcf5febd3f099ad5c60884e7e325369ddca3`.
<!-- edition:end -->

Use a value function to compute a result from its inputs. Use a logical procedure (`fn`) to specify which of the caller’s places it reads, edits, consumes or initializes. A *place* is a typed location, such as a parameter or a field of a record. The frontend lowers both forms to Core, which checks every continuation before interpreting the procedure graph or compiling it for a native caller.

![Surface, admission and Core execution, with separate native trust boundaries](../../assets/spec/layers.svg)

## Reading this specification

| Question | Start here |
| --- | --- |
| What does a Surface module look like, and how do I run it? | [Bounded sum](#a-complete-source-example), [toolchain and quick start](../README.md) |
| How do I declare a procedure that returns a borrow or several results? | [Typed modules](#s-frame-002), [physical frames](#s-frame-001), [call arguments and results](#resolved-frame-calls) |
| What happens if a check or a call fails? | [Value outcomes](#vc-003), [cleanup on refusal](#framed-refusal-cleanup), [ownership](#vc-004) |
| Can I use or edit a value while a task holds a reference? | [Loans and their backing](#vc-005), [validity](#vc-006), [scoped work](#vc-008) |
| Can a C or Rust caller use this entry? | [Host admission](#vc-013), [build and export guide](../BUILDING.md), [target matrix](../../docs/spec/CPU.md) |
| Which parts of this draft can I rely on? | [Implemented CPU programs](#typed-cpu-programs), [conformance clients](#cpu-conformance), [open boundaries](#conformance-and-open-boundaries) |

**MUST**, **MUST NOT**, **SHOULD** and **MAY** specify requirements for the profile named by a rule. A **candidate** describes a proposed feature. An **implemented Core target** identifies a Core capability that a future Surface frontend could use. For an implemented Surface feature, read the source form, admission conditions and supported host entry together. The [conformance manifest](../../docs/spec/compatibility.json) identifies which examples have executable checks.

Each `VC-` identifier names the same obligation in the [Core specification](../../core/spec/SPEC.md). An `S-` identifier names a Surface rule. Link to these stable IDs when citing a contract. The grammar defines well-formed text. Type checking, ownership checking and Core admission determine whether a particular program can execute. The [maintenance workflow](../../docs/spec/README.md) explains how to revise both specifications.

## A complete source example

The [bounded sum](examples/sum.vive) adds the integers from 1 through `n`. The argument has domain `Count`, which includes 0 through 20. The result has domain `Total`, which includes 0 through 210.

```vive
module spec.triangle;

domain Count = 0..20;
domain Total = 0..210;

pub sum_to(n: Count) -> Total {
    i := 0;
    total := 0;
    while i < n {
        i++;
        total += Total(i);
    }
    return total;
}
```

`:=` introduces each local binding. The comparison with `n` gives `i` the domain `Count`, and the return contract gives `total` the domain `Total`. Each iteration increments `i` with `++` and updates `total` with `+=`. `Total(i)` converts the current count to the domain required for addition. Every intermediate value must satisfy its inferred contract.

After [building the compiler](../README.md), run the example from the repository root. For input `4`, the loop accumulates 1, 3, 6 and 10.

<!-- vive:run -->
```sh
./surface/vive run surface/spec/examples/sum.vive --entry sum_to --inputs '[4]'
```

```json
{"value":10,"status":"ok"}
```

For input `21`, the entry guard rejects the count before the first iteration. The command exits with status 1.

<!-- vive:run exit=1 -->
```sh
./surface/vive run surface/spec/examples/sum.vive --entry sum_to --inputs '[21]'
```

```json
{"status":"trap"}
```

The [integration check](../tests/cross_layer/integration.py) exercises both inputs. For a view of the same loop as explicit branches over places, read the [hand-authored Core counterpart](../../core/spec/examples/sum.vive).

## Typed CPU programs

Value functions and logical procedures can share a module. A source package can also supply physical Core procedures. Each procedure has a checked entry, a success exit and a refusal exit. The [target matrix](../../docs/spec/CPU.md) lists the host interfaces available for these programs.

<a id="s-frame-002"></a>
**S-FRAME-002 - Typed modules.** Both `module` and `frame module` admit braced logical procedures. Their signatures use the same types, modes, named results, refusal results after `!` and returned origins as [indented procedures](#physical-frame-procedures). End each statement in a braced body with a semicolon. A single expression can follow `=`. In an ordinary module, `pub` exports a declaration. Other declarations are local to the defining module.

After the exits written in a logical procedure header, `=` or `=>` introduces an inline body. For example, `fn next n:word -> word => n +% 1` returns a word. A list of expressions supplies named results in order. Both markers also work after a named signature. Given `signature Step n:word -> value:word, limit:word=4`, `fn next:Step => n +% 1` returns the incremented value and the default limit. The signature supplies every exit. A signature with no results cannot return a value. The following indented interval may contain whitespace and comments. Further visible tokens require an ordinary indented body. Standalone `//` and multiline `/* … */` notes can separate logical declarations or precede the first one in a logical module.

In a braced logical body, `drop value;` and `clear value;` can take a nonempty comma-separated list of place names. Indented bodies use the same form with a newline terminator. The operation for each named place follows the Core disposal or vacancy rule. [Braced example](../../core/tests/integration/typed_modules/frame.vive)

A value expression can call a monomorphic logical procedure with live word, `bytes`, `mutbytes` or `span` inputs and one fresh word result. A physical word maps to the full unsigned Word domain. Conversion to a narrower domain must be explicit. A place procedure calling a restricted value function must establish that the inputs satisfy the entry bounds. These rules apply to direct file imports and archived package imports.

```vive
module rows;

pub record Row<T> { revision:word; payload:T; }

pub fn payload<T>(row:ref<Row<T>>) -> item:ref<T>@row {
    item = &row.payload;
}
```

`row` borrows an existing record. `&row.payload` selects the field inside that record. The result annotation `@row` tells the caller to keep the record alive while using `item`. [Loan origins](#vc-005)

<a id="s-module-023"></a>
**S-MODULE-023 - Composition by procedure.** Calls can recurse, including across source forms and package implementations. Inference must establish one consistent contract for every function in a recursive component. Calls may run indefinitely. Lexical imports must form an acyclic graph. The loader checks all declarations in each unit, including unused ones. A public function exposes a closed signature, and forwarding derives its types, modes, outcomes and effects from the imported target.

In a braced module header, spaces and comments can surround a dot. For example, `module util /* qualifier */ . steps;` declares `util.steps`. A line-based import writes the qualified name as one token. [Module header reader](../../core/Vive/Surface/Preamble.lean)

A local module owns its exact declared name even when another local module has the same generated package-qualified spelling. For a package `owner` containing both `owner.a` and `a`, `import owner.a as q` selects the authored `owner.a` in either manifest order. A forward to `q.id()` retains that member’s callable grant and result. [Local scope proof](../../proofs/lean/ViveProofs/Effects/Package/Locals.lean)

Among dependencies, an exact package-qualified name takes precedence over a colliding short module name. If package `alpha` exports `x` and package `beta` exports `alpha.x`, use `alpha.x` and `beta.alpha.x` to select the two modules. If several distinct providers share the highest-priority spelling, lookup MUST reject it as ambiguous. In particular, two versions of one package cannot both supply the same qualified name to an import. [Dependency scope proof](../../proofs/lean/ViveProofs/Effects/Package/Scope.lean)

In a mixed package, a physical file and a braced module both resolve a declared package module before looking for a file. An import alias MUST name just one file or module path in its scope. For example, `import low as m` and `import high as m` reject in either order. Use `import low as l` and `import high as h` to distinguish `l.read()` from `h.read()`. [Core package contracts](../../core/spec/SPEC.md#package-contracts)

An explicit import alias resolves a qualified name before the enclosing module’s name. In `module relay` with `import lib as relay`, `relay.id` selects `lib`’s public `id`, and an unqualified `id` selects the local declaration. Public forwarding uses the same lookup. [Qualifier resolution](../../proofs/lean/ViveProofs/Effects/Package/Qualifiers.lean)

In an ordinary value body, a field expression such as `p.a` uses the local value `p`. A qualified call such as `p.next(p.a)` selects the imported function even when the local record and the import alias share a name. An import alone does not introduce a value. [Package example](../../core/tests/integration/packages/import_contracts.py)

In a manifest value module, a public nominal type can use its registered module name or package-qualified module name in a signature, a local annotation or a `Result` payload. An explicit import alias takes precedence. A private function can use its own module name to qualify a local private type. A registered type reference does not import a callable. [Annotation agreement](../../proofs/lean/ViveProofs/Effects/Package/Types/Locations.lean)

In a logical body with `..p:Group`, a type or callee can also have
the same spelling as a group member. For example, `p.next(p.next)`
calls the imported procedure with the input named `p.next`. An
explicit type annotation names the imported type. A loan origin after
`@` still identifies the input.

In a forward with named arguments, the shared header gives each label its position. The implementation can rename its formals, including by swapping two names. The bound expression and its loan origin still occupy the corresponding header position. For `leaf(first:N,last:N)` implemented as `leaf(last,first) { return last; }`, a forward binding `first:3` returns 3 for any accepted second argument. [Forwarded labels](../../proofs/lean/ViveProofs/Inference/Package/Implementation/Labels.lean)

A repeated shared prototype constrains the positional contract. Its parameter names belong to the prototype. The implementation binds its body with its own names regardless of declaration order. In a paired package the physical worker must agree with the resolved logical header on ordered nominal types, access modes, the result and explicit parent origins. Public labels must be unique. An omitted parent can be inferred. [Prototypes](../../proofs/lean/ViveProofs/Effects/Package/Prototypes.lean) · [Paired contract](../../proofs/lean/ViveProofs/Inference/Package/Implementation/Paired.lean)

Package publication keeps the defining origin of each reachable qualified type. A consumer resolves a signature using its producer’s bindings, including through forwarding and archive loading. A locally declared nominal with the same spelling and bounds remains a distinct type. When a local `Bytes` or `Words` declaration shadows a forwarded builtin view, its header can use the exact producer origin, such as `owner@1/a.Bytes`. [Published types](../../proofs/lean/ViveProofs/Inference/Package/Nominal/Bindings.lean) · [Builtin views](../../proofs/lean/ViveProofs/Effects/Package/Types/Builtin.lean)

The checker determines admissible values, modes and capabilities at the point of use. Each procedure’s inputs, grants, effects, cleanup and export eligibility depend on that procedure and its calls. A signed value keeps its interpretation beside a byte or word view, provider, host input or opaque resource. Each projected provider formal must match its selected Core declaration. The selected entry’s contract determines the available ABI. Native grants and target requirements include reachable callees.

In the typed CPU profile, this rule supersedes graph-wide exclusions, caller counts, operation placement restrictions and source-size limits in earlier S-MODULE, S-ITER, S-OWNER, S-RECORD, S-OUTCOME, S-LIBRARY and S-INFER rules. Apply the local type, custody, loan, validity and provider checks to each call. For the exact earlier refusals and the revision they describe, see the [earlier reference and fixtures](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md).

## Physical frame procedures

<a id="s-frame-001"></a>
**S-FRAME-001 - Physical frames.** A physical frame describes named places and the live values a caller supplies or receives. A `frame module` declares these places directly. A `surface frame` body inside a Core procedure uses the surrounding declaration. Both forms lower to located Core declarations for the ordinary checker, interpreter and native backend. The [Core file procedure reference](../../core/spec/SPEC.md#file-authored-procedures) defines the shared frame and exit rules.

```vive
frame module digits;

proc split(val x:word, low? high?:word) ok(=, low, high) err(=, low) {
  if x == 0 {
    return err(low = 7);
  }
  return ok(low = x & 15, high = x >> 4);
}
```

Here `val x:word` passes a word by value. `low? high?:word` declares two vacant words. Within a group, the type and any leading `val` apply to each name. A vacancy marker applies only to the name it follows. Use `read x y:word` to require checked readonly access to both inputs. Use `edit state:State` to bind a retained input for updates to the caller’s place, including across a native export. Separate groups with commas. Each exit lists the live places its caller will observe. The `=` includes the live entry places. For input zero, this procedure takes the failure continuation with `low` initialized to 7 and `high` still vacant.

On either exit, assignments evaluate their right-hand sides in the declared destination types before writing any destinations. For example, with live bytes `a` and `b`, `return ok(a = b, b = u8(n)?);` keeps both values if the conversion refuses. Write `move source` or `move(source)` to consume a named place during evaluation. For example, `return ok(first = move second, second = move first);` swaps two owners without copying either one. A procedure that has already initialized its outputs can finish with `return ok;` or `return err;`. Core checks the resulting places against that exit even when a branch or call has changed their state. [VC-003](#vc-003)

A procedure can declare a type parameter, use it in the physical layout, and call another procedure with an explicit type argument. An invocation such as `invoke take_payload<word>(box, item) else clean;` binds the caller's places to the target's frame. Core checks the instantiated types, transfer of the owning `box`, and which places are live at `clean`. It also checks operation calls such as `ref.local(key, item);` and `drop(key);` against the ordinary loan and release rules. Use explicit place operations for moves, borrows and resource construction. Scalar expression assignment computes a value. [VC-004](#vc-004) · [VC-005](#vc-005) · [Worked generic owner and split-exit example](../../core/tests/integration/source_forms/frame_places.vive)

Ordinary value modules may include a physical `proc` with live word or view inputs and one fresh word on success. It uses the ordinary expression call convention. Use a logical `fn` or a frame module for other physical signatures. A frame module may import another physical file, including a file containing ordinary Surface source. A package can bind a frame module's definitions to its shared logical interface and checks the physical entry and exit sets against that interface.

The public `api` of a physical module includes the frame of each public
`proc` and `method`. A method's declared inputs and both exits contribute
to the module fingerprint. Typed groups expand to individual slots.

Physical declarations use Core's existing carrier types, ownership and requirement inference. Word expressions and structured control in a physical body lower to ordinary Core operations. The declared frame can carry several borrowed inputs, multiple results, or no value result. The caller still has to satisfy Core's aliasing, liveness and capability rules at each operation. Target-specific instructions and foreign calls retain their existing provider, target and trust boundaries. [VC-001](#vc-001) · [VC-006](#vc-006) · [VC-013](#vc-013)

### Declare inputs and the two exits

A physical module can define an indented logical procedure using `fn`. A parameter group gives several places one type and mode. An ordinary input retains its place on both exits. `edit` allows an in-place update, `val` requests value transport and `take` consumes the place on success. The ordered list after `->` names the values returned on success. An output declared there is vacant on entry. A previously declared `take` parameter may also be returned.

A leading `view` in a logical input group requests ordinary read access
for each place. This also overrides a mode inherited from `signature edit:`.
The type stays the same. For example, `view g:Group` and `g:Group` each
declare one input. `view:Group` names a place, and `g view x:Group`
names three. To declare two inputs named `view` and `g` in that order,
write `view:Group, g:Group`.

In parenthesized inputs, `=integer` gives every name in the group
the same default. The group must hold ordinary or `val` integers
and the literal must fit every resolved type. Transparent aliases
preserve the underlying literal type even when a type argument
chooses the integer width or floating-point precision. For example,
given `type Id<T> = T`, an input `delta:Id<i8> = -1` has the same
range as `delta:i8=-1`. Once a group has a
default, all later input groups must have defaults. A positional
logical call may omit any number of these trailing inputs.
For a bare `..`, an explicit argument wins. Next use the visible
place of the same name, then the default if the place is absent.
For a named input group such as `..p:Point`, a call with `..p` forwards
the group members. An absent optional member uses the callee's declared
default. Named overrides and any requested lexical fallback resolve
before the default. A vacant, moved or ill-typed place is still an
error. Record field ranges and `..0` keep their own rules. Core calls
and the native interface still use the complete frame. Changing a default changes calls
that omit it when those callers are rebuilt.

In an indented file, `fn` and `pub fn` both export a procedure. In an ordinary braced module, `fn` is local and `pub fn` exports the procedure. [Imported procedures](../../core/tests/integration/source_forms/logical_calls.vive)

A private logical procedure can start with `private` and its name. For instance, `private identity n => n` declares the same procedure as `private fn identity n => n`. Use the explicit `fn` if the name starts with a declaration keyword such as `table`, or with a quoted token. The same rule applies in braced modules.

A logical procedure can return one anonymous value. Write `fn identity n:word -> word = n`, or use `fn identity n => n` when `places: word` supplies the type. An indented body can follow either header. An explicit refusal clause can follow a written result type. An expression call receives the value. A frame call supplies its destination by position, as in `if try identity(.., answer)`. That destination is vacant on entry and live only on success.

For a single bare name after `->`, a parameter or named place default takes precedence. Otherwise a builtin type such as `word` or a name starting with an uppercase letter such as `Row` denotes an anonymous result type. Other bare names denote output places. A compound type such as `Box<T>`, `u8[]` or `&Row@src` is anonymous. A list of outputs always names places. Write `-> :Type` or, after parenthesized inputs, `): Type` to force a type, including a lowercase alias. Write `-> bytes:word` to keep an output named `bytes` whose type is `word`. These distinctions apply before nominal type resolution. [Pixel encoder](../../core/examples/byte_pixels.vive)

A dotted exit place MUST name an exact input group member. A taken
member returned on either exit keeps its physical input slot. For
example, `-> pair.left.box ! pair.right.box` returns the left owner on
success and the right owner on refusal. A single `-> m.Item` denotes
a qualified type if no such member exists. Write `-> :m.Item` to force
the type in either case. [Returned buffers](../../core/tests/integration/source_forms/frame_places.py)

With several named results, the last outermost line may supply the
values in order. A comma after the first expression begins a tuple.
For instance, `fn window pos size -> start stop` can end with
`pos, pos + size`. Callers can bind the results by their declared names.

For an anonymous result, the last outermost line of an indented body
may be a value. The line supplies the success role in the same way
as an inline result. A name, literal, field, index, contextual
constructor, parenthesized expression or operator expression can
occupy this position. A direct or receiver call that produces one success
value can also supply the result, as in `lookup(key)?` or `key.lookup()?`.
If a window argument is out of bounds, the call refuses before entry.
The callee has made no edits and its fresh result slots are vacant.
If the callee enters and then refuses, it can leave declared partial
results. A named destination can receive one. An unnamed result must
permit forgetting, and its slot is vacant when the refusal handler runs.
A bare `..` can forward inputs to this call. Typed constructors such as
`Row(a,b)`, numeric operations such as `min(a,b)` and `fma(a,b,c)`,
code masks and floating `static(...)` expressions can supply the
result under the same rules as a written `return`. Invocation policies,
explicit outcome edges and calls with complete frame destinations select
ordinary statements.
A conditional success can use a return rule. Other explicit exits use
`return` or `fail`. Evaluation, refusal and cleanup follow the ordinary
exit rules. [Located tail result](../../proofs/lean/ViveProofs/Parser/Layout/Terminal.lean) · [Executable cases](../../core/tests/integration/source_forms/logical_calls/results.py)

A rule `condition => result` is a successful conditional return. Write
the predicate and its result on one line wherever a procedure accepts
a statement. End the rule with a semicolon in a braced body. It returns
the result when the predicate is true and continues with the next
statement when false. For an anonymous result, a final outer sequence
of rules can end in a fallback expression.

```vive
places: word
fn extent origin size limit =>
  origin >= limit => 0
  size <= limit - origin => size
  limit - origin
```

The first true predicate supplies the result. For instance,
`origin >= limit => 0` evaluates as `if origin >= limit return 0`.
A call in the predicate or the selected result can be fallible, as in
`valid(key)? => lookup(key)?`. Each refusal follows its usual handler.
A tuple result can omit defaulted outputs. References, captures and
cleanup follow the same rules as a written return. In a `match`, the
outer rows select patterns and each arm can contain return rules.
[Located return rules](../../proofs/lean/ViveProofs/Parser/Layout/ResultRules.lean) · [Effectful conditions and outcomes](../../core/tests/integration/source_forms/ordered_value.vive)

An assignment or update accepts one rule on its header line or a group of
indented rules. For example, `flags |= active => mask` tests `active` and,
if true, performs `flags |= mask`. The first true condition selects the
ordinary store, including the destination's index checks, conversions and
any refusal. A refusal takes the surrounding handler. If every condition
is false, execution continues with the destination in its prior state.
A final `_ => values` supplies the assignment on that path. A fresh place
must be initialized on every path that reaches a read. Braced bodies use
`destination = condition => values;` or
`destination = { condition => values; _ => values; }`.
[Ordered assignments](../SYNTAX.md#assign-the-first-matching-value) · [Located stores](../../proofs/lean/ViveProofs/Parser/Layout/AssignmentRules.lean)

A `?place:Type` parameter reserves a vacant position anywhere in the caller’s frame. Its inclusion in each exit determines whether that exit publishes a value. A reserved place omitted from both exits provides scratch storage. The list after `!` names outputs or consumed inputs that must be live on refusal. A typed place after `!` introduces a fresh failure-only output. For example, B-tree entry returns an occupied handle and its value on success, and a vacant handle on refusal.

A lexical `signature name(...)` shares an interface among `fn name: signature` declarations in the same physical module. Ordinary Core callers and package exports use the resulting physical signature directly.

At the top level of a logical file, `pub signature Name` publishes a
nonempty input group. It resolves earlier splices, nominal names,
field selections, modes and argument defaults in the declaring scope.
A consumer can splice the group by name or under a qualifier.
Lenders refer to the resulting input paths. A local signature takes
precedence over an imported group. Direct and public imports follow
declaration family visibility, including diamond imports and ambiguity
between distinct inherited providers. Input group dependencies must
be acyclic. A package template root exports the resolved parameters
to source and archive consumers. [Input group examples](../SYNTAX.md#share-a-signature-across-procedures)

To reuse a whole local signature, write `fn echo: Echo = x` after
`signature Echo<T> x:T -> T`. The type parameters may instead belong
to the procedure, as in `signature Echo x:T -> T` and
`fn echo<T>: Echo = x`. Declare them once. A `cold` hint on either
declaration applies to the procedure.

In a braced module, end each named signature or `signature:` declaration
with `;`. The declaration applies to later headers in the same file.
Importers see each public procedure's expanded contract.

An interface method resolves signatures and place defaults
in the same scope as a function. Its first expanded input must still
be `Self` or `ref<Self>`. This lets several methods share the
receiver and the stores they edit.

In an input group, `..left:Point` splices a visible signature
`Point` under the qualifier `left`. If `Point` is a signature, it
must satisfy the input-only rules below. Its declared modes, types
and order are preserved. `left` names a group of places, so it
cannot be used as a single value or reused as an input or result
name. A qualified input like `left.x` can itself have fields.
Nested signature groups retain their full paths. Use those paths as
labels in a named suffix or after a range. Given `signature Point x y`
and `fn score ..left:Point ..right:Point => left.x +% right.y`,
`score(a, b, right.x: c, right.y: d)?` supplies the four inputs in
order. A same-named group in the caller affects the operand expression
only. The label names the callee's member. Each component is a field
name and can use a contextual word such as `view`. After a source group,
`score(..first, ..second, right.x: c)?` and
`score(..first, ..second, x: c)?` both replace the first member of
the second group. In `score(..first ..second right.x: c)?`,
the second `..` is separate from `first` and attached to `second`,
so it starts another group. A trailing `..` as in `..first..` or
`..first ..,` still requests lexical fallback.
After several source groups expand, the last
fixed group can be followed by ordinary positional operands and
an ordered named suffix. Labels immediately after the group
override its members first. For a later input with the same short
name, supply its value positionally. Any omitted trailing input
or record field must have a declared default. A same-named local
does not replace that default.

A complete frame call expands each input group at its declared width,
even when the call uses only one group. Given a logical procedure
`combine(..point:Point, delta=7) -> total ! code`, write
`if try combine(..left, total: n, code: why)` to supply the two
members of `left`, use the declared default and name both destinations.
With `..left, .., total: n, code: why`, a visible `delta` takes precedence
over the default. The callee’s entry and exit masks still apply.
[Qualified inputs](../../core/tests/integration/source_forms/frame_places.py)

In a borrow annotation,
a source name resolves within the nearest enclosing group that declares
it, then in procedure scope. If `..left:Row` and `..right:Row` each
include `cursor:Position@data`, each cursor belongs to its own group's
`data`. An output type can name one input explicitly, as in
`Position@left.data`.
A local function sees the signatures and type defaults visible at its
enclosing procedure's header. As in a top-level declaration, `=>`
introduces one unnamed result of the default place type. Its body can
be a value on that line or a block. A local formal or group hides an enclosing
group of the same name throughout the local body. Other groups remain
available for capture. Each lender in an alternative or simultaneous
loan resolves within that scope. A result annotation alone does not
capture a place.
[Header rule](../../proofs/lean/ViveProofs/Parser/Headers/InputGroups.lean)

When `Type` names a record, `..name:Type` opens the direct fields of one live record input. The group `name(first second):Type` selects named direct fields in order, as `place name.first, name.second` at entry. Both forms accept the ordinary input modes, including `edit ..name:Type` and `edit name(first):Type`. The whole place, its permissions and its place on each exit are unchanged. A selection can use the named role type from `signature:` or a named `places` declaration. Given `signature: row:&Span`, write `row(low high)` to select those fields or `row(..)` to open the whole input. A type annotation overrides the named role. An unannotated `..name` in input-group position splices a visible signature of that name. Otherwise it opens the fields of the explicitly typed role, as `name(..)` does. This form cannot open a vacant parameter or a result. Parameters, results, field aliases and named selections have priority over a header wildcard, regardless of input order. Use `name.field` for a field whose short name is already bound. Two wildcards that supply the same remaining name require an explicit selection. Named selections and local `place` bindings must be fresh in their scope. [Checked live inputs and exits](../../proofs/lean/ViveProofs/Parser/Headers/Exits.lean)

In a parenthesized input list, `..Name` inserts the inputs of an earlier signature in the same file. A signature can include groups and add its own inputs and exits. Expansion happens once, at the declaration, so a group cannot refer to itself or to a later group. Each reference occupies a whole comma-separated group. The signature must have at least one input and no type parameters, placement hint, frame states, vacant places or exit clauses. Each place keeps its name, mode and written type. Omitted types use the surrounding `places` declarations as in whole-signature substitution. Duplicate names are rejected. The caller ABI and both exits are those of the expanded declaration.

```vive
signature Sample(edit total:word, value:word)
signature Weighted(..Sample, weight:word)
fn add_sample(..Weighted)
  total += value * weight
```

A static loop can declare `signature Pair{i}(edit row{i}:mutbytes, size{i}:word)` for each index. A procedure can then take `..Pair0, ..Pair1` in order. [Input groups and both exits](../../core/tests/integration/source_forms/logical_calls/arguments.py) · [Substitution proof](../../proofs/lean/ViveProofs/Parser/Headers/InputGroups.lean)

A logical procedure or named signature can list its input groups directly after its name. In `fn grow edit cap val shift`, `cap` names the caller's edited place and `shift` names a detached value. A mode begins a new group. A type annotation, field selection or named splice completes a group. For example, `fn inspect ..Bounds row(first last) limit` takes the inputs of `Bounds`, the record `row` whose fields it selects, and an ordinary `limit`. A comma can end a group explicitly, including when an ordinary input follows untyped edited names. Grouped names before a type annotation share that type. Procedures with empty frames can use `()`. The reader normalizes both header forms before expanding named inputs, so they share the same type defaults, ownership on both exits and caller ABI.

Both exits accept groups of names sharing a type. After `->`, an annotation
applies to every name in the group. After `!`, it applies to the last name
and all earlier names without a declared type. In
`-> low high:u8 count:word ! count tag code:u8`, `low`, `high`, `tag`
and `code` are bytes. Both exits use the same word `count`. An explicit
annotation on a shared place must match its type. Earlier names from
named place declarations also keep their type. With `places: word`,
use `! tag, code:u8` to give a fresh `tag` the module default.

Parenthesized inputs can omit the comma after a type, default, field
selection or signature splice. In `fn mix(x:u8 y z:word=1)`, `x` is
a required byte and both words default to one. Use a comma to end a
group of untyped names or before a borrowed role such as `&row`.
Commas inside type arguments keep their usual meaning.

Direct and parenthesized lists accept a signed integer or the `min`
or `max` of a built-in integer as a default. This also applies to a
defaulted output suffix. For example, `cap:word=u8.max` defaults to
255. In
`fn add x:word step:word=1 -> word = x +% step`, the first `=`
supplies the optional input and the second starts the body. A default
also works at the end of a named input signature and before `=>` or
`!`. See the [bitmap operations](../../core/std/bitmap.vive).

`places: word` sets the type of subsequent unannotated logical parameters, results and locals in that module. An explicit annotation takes precedence, followed by a named place declaration, then the module default. A named frame such as `fn seq_init(%Deque.empty) -> %Deque` uses the existing ordered fields and private names of the Core frame. Each omitted exit preserves the incoming frame state. A trailing `cold` before the opening parenthesis retains the worker placement hint.

In `places left right:word ready:bool`, the annotation closes the group of
names sharing its type. A comma between typed groups is optional.
Use `signature: row:ref<Row> left right:word` for named types
that apply only to later procedure headers and named signatures in
the file. A local named `row` in another body keeps its own type.
Physical instruction labels such as `signature:` and `columns:` inside a
`proc` leave these file settings unchanged. An explicit annotation
wins. Each name may be declared only once
across `signature:` and named `places` declarations.

`signature edit:` declares named types with an input mode.
For example, after `signature edit: dst scratch:mutbytes`,
a bare `dst` or `scratch` in a later input list means an editable
mutable byte view. Each opened role follows the same rule.
An explicit mode or type supplies the parameter's own mode.
Output names follow the ordinary named type rules, and a local
uses its own body scope. The exported signature records each
effective mode. An invocation supplies the same permission as
if the header had spelled out `edit`. [Default declarations](../../proofs/lean/ViveProofs/Parser/Headers/Defaults.lean) · [Executable cases](../../core/tests/integration/source_forms/logical_calls/declarations.py)

In an input list, `&name` borrows the value type declared for `name`
by a named `places` or `signature` declaration. The parameter has
type `ref<T>` for the declared type `T`, and inherits its field
selection. It lends those fields for reading. The marker consumes
one name, so in `&left right` the input `right` follows its own
declaration. A missing named type is diagnosed at `name`. The
[parser relation](../../proofs/lean/ViveProofs/Parser/Headers/Parameters.lean)
records the type, selection and permission.

A live input may select a nested or indexed [place](#forward-named-places-and-select-continuations).
For example, `edit records[i].count:Rows` binds `count` and
`edit records[i](count kind):Rows` binds two fields. The argument
and its type describe the whole root `records`. Each index is a literal
or a place available at entry. Its value is captured once. The
projection checks the current row on each use, so an unused opening
does not require the row to be present.

An unannotated live input inherits the selection declared in
`signature:` or `signature edit:`. A new selection replaces that
default. A written type suppresses the inherited selection. An
explicit mode changes the permission. An output or a vacant parameter
inherits only the type. All names obey the usual scope and loan rules.
See the [selection grammar](../../proofs/lean/ViveProofs/Parser/Headers/Selection.lean).

A module can declare common parameter and result types with `places src:bytes, at count:word`. A later signature can use `src`, `at`, or `count` with its declared type. An explicit annotation in the signature takes precedence. A place declaration introduces no value and allocates no storage. Modes and refusal outputs belong to each procedure. Generic type names are resolved in the scope of the procedure that uses them. Imported procedures expose their fully resolved signatures.

For a generic call with one success result used as an argument, a known parameter type of the enclosing call can fill in missing type arguments. For example, if `visit` expects a `view<Row>`, `visit(byte_view(data)?)?` infers `Row`. An unbound parameter of the enclosing call supplies no type. If the result type remains undetermined, give the inner call an explicit type argument or bind it to a typed place.

A result such as `rows:view<T>@data` ties the returned view to the actual input. An expression call can bind it directly, even when a type alias names the view. A caller that returns the view must still declare a compatible origin. [Typed view example](../../core/tests/integration/object_views/README.md)

Ordinary concrete scalar inputs of a logical `fn` MUST satisfy the checked
readonly effect contract. Explicit physical operations and calls obey the same
`edit` requirement as expression assignment, including effects before ordinary
refusal. Self-writes and mutation followed by restoration require `edit` under
the existing conservative certificate. Unknown or unproved effects do not gain
readonly permission. A `val` input retains its independent local-copy rule.
A physical `proc` requests the same check with `read` in a typed input group.
When a method promises a read, each implementation must declare that
position readonly and pass the check after substitution.
An explicit `edit` binds a retained input for in-place updates. Unmarked
physical places keep their existing write-back rules.

Each source slot records its access mode. Core numbers readonly requests
after expanding the frame. Requests MUST NOT count as evidence. Concrete
generic instances, including programs without a method table, and imported
worker permissions use the checked scalar-effect boundary. Rebuild compiled
images without source slot modes. Logical writers must declare `edit`.
The physical argument layout stays the same.
[Independent effect controls](../tests/readonly-effects/CONTRACT.md)

### Infer private word parameters from their callers

In a plain Core-facing file, a local monomorphic private helper MAY omit word
input types when exact constraints determine them. A direct positional physical
call supplies the explicit type of each caller place. A direct private logical
call equates its actual formal's cell with the corresponding callee input cell.
In the outermost body scope of a typed public logical caller, its formal
places supply their declared types. Nested public scopes can shadow those
places and require explicit private input types. Only header annotations,
declared type defaults and explicitly typed physical caller/local places
supply ground contracts. Literals, name spellings and body
arithmetic MUST NOT select a word default. Every missing input MUST resolve to
exactly `word`; exact conflicting contracts or unresolved cells MUST refuse.

A private helper reads the same preceding signatures as a fully typed
procedure. After `signature edit: saved:word`, a private header
`remember(value, saved)` declares an edited word for `saved`. A physical
caller can determine the missing type of `value` (VC-004, VC-012).
The input types of `private fn relay: Bounds` come from `Bounds`.
If `Bounds` contains `..limits:Pair`, a member such as `limits.high`
is a direct formal place. It can supply type evidence just like a
separately written input.
A logical call can omit trailing defaults or name later inputs in
declaration order. For example, `limit(limits.x, ceiling:limits.bound)?`
can skip a defaulted `floor` before `ceiling`. The supplied place
determines the type of the named input. A parameter written
`limit:word=7` supplies its declared type to the component. A parameter
written `limit=7` still needs its type from a declaration or a caller
that supplies the argument.

The private-call extension accepts direct call statements in a separate
body, optionally followed by `?`. Write `within(x limits.high)?` or
`within x limits.high ?`. A direct call can supply the whole returned
value, as in `return next(x)?`, or the entire outcome test before an
indented body, as in `if !try within x limits.high`.
Each actual MUST be a direct formal place. A local declaration or a
loop index such as `n` in `for n in 0..2` can hide a private formal.
The local cannot supply that formal's type. Leaving the block restores
the formal.
In `valid(valid)?` only the callee denotes the helper. The argument
names a place. The ordinary call binder checks any `edit`, `move` or
`&` mode on an argument. Private inference does not
admit arbitrary expression calls, assignments of call results, `invoke`, nested
or compound calls. Both sides of each participating new private edge MUST have
only absent or exactly `word` formal annotations, including explicit outputs.
A non-word or owning frame requires the ordinary fully annotated path; this
permission infers no ownership or resource contract.

A selected private component uses eligible typed headers as ground constraints. A typed intermediate header must preserve conflicts from other callers. Formal identities are local to a declaration and parameter. Selected names must be unambiguous. For recursive components, every missing contract must resolve consistently before lowering.

The same solved per-line overlay MUST feed both cached header passes, retaining
original source bytes and sites. Modes, readonly obligations, result types and
both ordinary exit masks remain explicit and receive normal Core checking.
A result declared `:vacant` keeps its ordinary flow typing. Only omitted
input annotations start an inference component or receive a solved type.
Selected inference requires local metadata without imports/includes or foreign
declarations. Public, generic, inline, borrowed, owning and foreign interfaces
receive no new inference permission. Unrelated valid typed generic/inline/
signature-backed declarations retain their ordinary path. Files with no selected
holes, including fully typed and declared-default controls, bypass the inference
prepass. The original call-free cohort and its evidence remain preserved.

```vive
private fn width_step(byte, maximum, edit marker, edit width)
  ebml_width(byte, maximum, edit marker, edit width)?

private fn width_route(byte, maximum, edit marker, edit width)
  width_step(byte, maximum, edit marker, edit width)?
```

The [complete private-call example](../../core/spec/examples/private-call-graph.vive) retains the
EBML leaf and physical observers. [Original call-free controls](../tests/inference/private-package/ebml/CONTRACT.md)
and [private-call contract](../tests/inference/private-call-graph/CONTRACT.md)
keep their distinct qualification cohorts. The scalar accessors expose the helper status, marker and width separately. On refusal, the reported values include partial writes. The [qualification record](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/spec/SPEC.md#physical-frame-procedures) identifies tool revisions, input histories and the observed accessor results.

### Resolve names and bind foreign procedures

In line-based source, `imports bounds detail/rows` at the left margin
loads `bounds.vive` and `detail/rows.vive` relative to the importing
file. A group accepts sibling names and relative paths, each with an
optional `.vive` suffix. It has the same visibility and order as the
individual file imports. A single path containing a slash also accepts
the optional suffix. Both `import ./channel` and `imports channel`
load `channel.vive`. The bare `import channel` selects the protocol. Write file groups outside
templates. A physical file path can use double quotes and JSON string
escapes in line-based or braced source. For example, write
`import "my files/rows.vive"` on its own line, or end the same import
with a semicolon inside a brace module.

A line-based caller can use `import alpha` and `import beta as right`
when both modules export a value function named `value`. The
calls `alpha.value(x)?` and `right.value(x)?` select their respective
providers using the lowered signatures. With `import alpha.vive`,
the caller and files that import it can use `value(x)?` directly.

Without `as`, a module name supplies its last component as the qualifier.
In line-based source, the three bare names `channel`, `publication` and
`transaction` select protocols. Use an explicit alias to select a module
with one of those names.

In a standalone file, `import std.utf8 as u` looks for a local module,
then the bundled value module and its checked provider. Value functions
and place procedures in one braced module use this same selection. A dotted name
without a bundled value module can select a named Core module such as
`std.map`. A path such as `import std/utf8.vive` selects a local file
or the bundled Core file.

A [package Surface unit](../../core/design/packages.md#select-standard-value-modules)
can import a bundled value module selected by its dotted name in
`std.modules`, such as `"std.utf8"`. Its Core provider is a dependency
of the value library. Selecting `"utf8"` admits the Core file directly.
Both forms share the same provider.

In a file-based program, a procedure can call its own declarations and the
public procedures in its transitive file imports. A file path opens the short
names of public procedures in a typed module. A local declaration takes
precedence, including a private one. In a registered package module, its
public procedures can be declared in another file of that module. Two paths
to the same imported module count once. Without a local declaration, a
short call to `value` offered by two files is ambiguous in either import
order. Write `import alpha as a` and call `a.value(x)?` to select one.
A qualifier is one identifier, even when the imported module name has
several parts. It belongs to the file that declares it. For example,
`import alpha` and `import tools as alpha` conflict even if `tools` is
registered in the package and `alpha` is a file module. Give one of
them a different alias. If `a.value` is
unexpected, check that this file declares the import and that `alpha`
exports `value`. A direct path can supply a short type name if it
resolves to one identity. An exact type name declared locally or in
a directly imported plain file takes precedence. Reordering the
[direct type bindings](../../proofs/lean/ViveProofs/CoreSyntax/Import/Nominals.lean)
preserves the chosen identity. If two typed modules offer `Cell`, write `a.Cell` or
select that type locally with `private type Cell = a.Cell`. The same
qualifier names the constructor in a package body, such as `a.Cell(x)`.
[Typed import examples](../../core/tests/integration/typed_modules/check.py) · [Local target proof](../../proofs/lean/ViveProofs/CoreSyntax/Frame/Linked/Names.lean) · [Qualifier proof](../../proofs/lean/ViveProofs/CoreSyntax/Import/Targets.lean)

To supply a procedure at composition
time, put `import proc NAME` in the file that uses it. The selected provider's
actual signature determines argument modes and both continuations. The call
requires a public definition when the program is linked. For example, the
[shared AAC coupling pass](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/aac/coupling/apply.vive) declares
`import proc aac_cce_span`. Its fixed and floating roots each supply a
definition. Package implementations use their package binding environment.

In a logical file, `types Lane: Packet Header` binds `Packet` to `LanePacket` and `Header` to `LaneHeader`. Each suffix is a separate identifier. `private type Row = LanePacket` binds a single name to a named type. Both forms apply throughout the file. A target MUST name a declared type in the file or its visible dependencies. Resolve the target in the ordinary type scope before adding any local names. An unknown target, duplicate local name or conflict with an existing type is an error, including for an unused binding. A generic type parameter in a declaration shadows a file-local name in that declaration. Type arguments apply to the resolved constructor, so `Packet<word>` denotes `LanePacket<word>`. Field types, procedure signatures and record constructors use the same bindings. Importers and generated interfaces see the canonical names. Declaration families and fragments resolve their expanded text in the file that instantiates them.

`types Lane: *` opens that family throughout the file. For a short
identifier `Packet`, look up `LanePacket` in the same visible type scope
as an explicit selection. Existing types, explicit local bindings and
generic parameters take precedence. The short name MUST identify one
canonical target across the open families. With `LanePacket` and
`SignalPacket` both visible, a local annotation such as `Packet[2]`
or a constructor such as `Packet(x)` reports the competing names.
Write the full type name or select `types Lane: Packet`. An ordinary
procedure named `Packet` keeps its priority in a call. In `Maybe.Some(x)`,
the same family rule applies to `Maybe`. Each qualified spelling retains
its ordinary binding.

A `types` selection can also name a visible code family. In a logical
procedure and its file or procedure `codes:` selection, resolve an exact
family first, then use the file's selected types and prefixes. A wildcard
suffix must identify one provider among the visible nominal types and code
families. For example, given `types Lane: *` and `codes LanePhase = Done`,
`Phase::Done` selects `LanePhase::Done`. Selecting the same family by both
names in one `codes:` list is a duplicate. The selected name applies to
qualified members, name and mask queries, length expressions, patterns
and static iteration within the procedure. In a declaration template
or generated table, put the `types` selection before its first use.
The projection reads the local code families declared so far and the
visible imported families. If a record and a code family
both match a short name in a static loop, choose one explicitly or use
its full name. An array count can use either spelling, as in
`u8[Phase.len]` or `u8[LanePhase.len]`. Column schemas use the
declared family name.

A file may declare one `namespace types Lane`. Each subsequent `struct`,
`record`, `variant`, `type`, `packed`, `resource`, `host` or `codes`
declaration appends its written name to `Lane` to form its public name.
For example, `struct Packet tag:word` declares `LanePacket`. The
directive opens `types Lane: *` and binds each of its declarations to
its written name throughout the file. An explicit selection of the same
target agrees with that binding. A conflicting selection is an error.
An earlier signature can use the short name for a later type. A record
constructor needs the preceding record layout under either spelling.
The two spellings denote the same type or vocabulary in constructors,
field spreads, column values, array dimensions and static loops. An
importing file uses the public spelling or its own local selection.
C declarations use the public name. Procedure qualification follows
the file's `namespace` directives. [Two providers with local Row types](../../core/tests/integration/packages/import_types.py)

In the same file, `calls lane: advance observe` selects `lane_advance` and `lane_observe` under the names `advance` and `observe`. Resolve each target in the original procedure scope, including visible imports. A missing or private imported target, a repeated name or a name already in scope is an error, even for an unused binding. The short name applies to calls in the file, including explicit type arguments and `invoke`. A nested function shadows the binding within its own scope. Importers and generated interfaces see the original procedure names. [Typed call examples](../../core/tests/integration/source_forms/logical_calls/declarations.py)

`namespace lane` qualifies each subsequent logical procedure in the file. For example, `fn advance(x)` declares `lane_advance`. A short procedure call in this scope first resolves to a visible procedure in `lane`, then to its enclosing module. Existing fully qualified names address the same procedures, including from Core and importing modules. A bare `namespace` resumes unqualified declarations. Places, types, labels, record fields, and an external provider's C symbol retain their declared names. An imported module does not inherit the caller's namespace.

`namespace lane for Packet` offers the subsequent logical procedures whose first live input names `Packet`, including references and generic applications, as receiver methods. For example, `fn advance(edit p:Packet, n:word)` declares `lane_advance` and lets a client write `packet.advance(n)?`. A new procedure namespace ends the binding. [Imported receiver calls](../../core/tests/integration/packages/import_methods.py)

For namespace lookup, a file sees public procedures in its direct imports
and any files they re-export. Write `pub import path.vive` or `pub imports a b`
at the left margin, outside templates. The singular form requires an
unaliased relative file path. After the first import, every edge on the
path to the procedure must be public for the short name to resolve.
Fully qualified names retain their ordinary transitive visibility.
Re-exporting a file preserves each declaration's origin, private layout
restrictions and native grants. It does not forward file-local bindings.

The same public paths carry declaration families and fragments. A local
definition takes precedence, followed by direct imports in their usual
order. If these leave a name unbound, a single re-exported definition
supplies it. Several paths to the same defining file count once. Using a
name supplied by distinct re-exported files reports an ambiguity.
Templates keep their source locations and expand in the caller’s scope.
The package manifest still selects the files that publish templates to
dependent packages.

A logical module binds a C provider with an ordinary logical signature. The binding is private by default. Prefix it with `pub extern c` to let direct importers call the bound procedure. For example, `extern c parse(job) -> width size ! failure = ff_parse` takes one live word and publishes width and size on success or failure on refusal when the module declares `places: word`. An explicitly positioned vacant argument keeps its ABI position among live inputs. A failure-only result can use a named place type or the module default. The C provider must return normally. The optional `noescape`, `threadsafe`, `threadsafe noescape` and `transfer` contracts select the corresponding Core foreign calling convention. A host grants the declaring module authority to use these symbols. Direct calls and provider aliases use the same argument order and success and refusal places as the Core declaration.

In `extern c add(x:word step:word=1) -> word = add_step`, the outer
`=` binds the C symbol. A logical call `add(x)?` supplies one for
`step`. The C function still receives both inputs and the result pointer.
See the [typed provider example](../../core/tests/integration/object_providers/README.md).

`calls lane: *` opens a procedure family for the file. For each unbound
call name `n`, query each open prefix `p` for the visible procedure
`p_n`. A single match selects that procedure with its type arguments.
Two matches are ambiguous and require an explicit selector or the full
name. Qualified names, explicitly selected names, local procedures,
active namespaces, declared types, parameters and primitive spellings
retain their ordinary meanings. Package admission observes missing
procedure and nominal lookups that can affect the choice.

To call a function or macro in a granted header, put its
[return convention](../../core/design/packages.md#call-a-function-or-macro-from-an-existing-c-header)
after the symbol and before any effect clause. For example,
`extern c noescape locate(data:bytes) -> key:word = key_at(const char*) nonnull`
passes a pointer and a byte count. A null result refuses.
Write hints in C argument order. Use `_` or omit trailing hints
to pass the corresponding inputs unchanged. A byte view with
`len:T*` passes its address and a pointer to a count initialized
to its length. Writing that count does not resize the view.

After a single C name, `thread_local` or `global` selects a generated
word initialized to zero. With no inputs, read it. With one word input,
replace it and return its previous value. These declarations take no hints
and require the same native grant as a call. See the
[cell scope and ordering](../../core/design/packages.md#share-a-word-between-native-workers).

Use `.member(const Type*)` or `.member(Type*)` to read one field of a
header-defined record. The sole input must be a word retained on both exits
under `noescape`. A null receiver refuses, even for a `nullable` result.
For a scalar member use `value`. For a pointer use `nonnull` or `nullable`.

With no inputs, `const NAME` reads a scalar or pointer by name and
`address NAME` takes its address. `defined NAME value` reports macro presence
as a boolean or word. `sizeof(Type) value` and `alignof(Type) value` return
the size and alignment in bytes as words. Each form accepts a single C
identifier and publishes one fresh result
on success. Native emission requires a grant for the declaring module.
The host must supply the matching C declarations and keep referenced objects
live. [Header reads](../../core/design/packages.md#read-a-member-or-constant-from-a-c-header)

`out:T*` passes a pointer to a fresh native scalar. It takes no
input. `inout:T*` initializes the scalar with the next value
input. Both return fresh results. For a pointer-valued result
use `T**` or `const T**` after the hint. The corresponding
Vive value is a word, which can be zero.

For an output object with a pointer member, `out:Type*.field` passes
the address of a fresh `Type` and publishes `field` as a word on success.
The provider header declares the complete type. For example,
`key_info(const Key*, out:Match*.key) nonzero` returns the selected key
when the lookup succeeds.

After any direct C result, list the values from `out:`, `inout:`
and `len:` in their order in the C call. They are published only on
success. The provider must initialize each fresh output on success
and cannot retain the address of a temporary. With `nonzero`,
any nonzero return means success. With `zero`, only zero does.

With `value`, a scalar or public C product crosses by value. The product
uses its generated C type in parameters and results. A native
`float` or `double` uses `f32` or `f64`. A returned address is a word
whose lifetime the host must honor. See the [Core rules](../../core/spec/SPEC.md#native-return-conventions)
for the allowed input, result and refusal shapes.

A stateless callback getter has one fresh word result and the form
`extern c noescape action() -> ptr:word = callback(Key*) void via advance`.
It returns the address of a private `void (*)(Key *)` entry. Each invocation
passes the pointer as a word to `advance` and discards its checked status.
For a C call taking a callback address, `fn:Action` casts the word
argument to the header's `Action` function pointer typedef.
[Callback lifetime and grants](../../core/design/packages.md#give-c-a-stateless-callback)

To call a C function supplied by the host, write `*fp` in place of
the symbol and name `fp:word` as the first input. A zero address
refuses without invoking the function. Hints apply to the other live
inputs. Use `value` for a scalar or public C product result. `value(size_t)`
names an explicit C scalar type. Pointer modes require the exact pointer type, for
example `nullable(const void*)`. Status modes use C `int`.
The [native call example](../../core/design/packages.md#call-a-c-function-supplied-at-runtime)
explains the declaring-module grant, signature and lifetime obligations.

With `noescape`, `ref<T>` and `edit item:T` can pass the address of
a native object. Shared references require a const pointer cast.
For a named or addressed function, `data:char*` passes a byte view
without its length. Use `data:const char*` for read-only bytes.
`end(view)` succeeds only if the returned pointer equals the original
end of the named byte view. Refusal leaves earlier writes in place.
[Exact-length writer](../../core/design/packages.md#pass-a-byte-address-without-its-count)

### Pass arguments and receive results

<a id="resolved-frame-calls"></a>
A logical call uses the signature visible at its call site. The frontend
resolves local declarations, imported procedures and foreign bindings
before elaborating the body. A namespace abbreviation such as
`advance` for `lane_advance` uses the declaring file and its direct
imports. A fully spelled public name can resolve through the linked
compilation unit. A package uses its declared import aliases.
The frontend substitutes concrete type arguments and binds
inputs in declaration order. Supply an edited place with `edit place`, a
consumed place with `move place`, and a projected borrow with
`&record.field`. A returned view keeps its origin in the corresponding
caller argument. A tuple binding receives results in the order named by
`->`, including a consumed input that the callee returns. A direct
`return pair(x)?` forwards the results to the caller's declared
destinations in that order. A generic call infers temporary storage
types by matching the formals to known argument and destination
types. A concrete type argument supplies missing type information.

An enclosing generic call can specialize the input type of a nested
call, constructor, integer literal or integer conditional expression.
It uses the declared types of sibling places, including later arguments,
and known success destinations. The ordinary type of a computed
argument can determine the shared type parameter for a bare numeric
literal or a `.(...)` constructor. A bracket list containing only
these forms or nested lists of them can use that same context.
With `fn first<T>(a b:T) -> value:T = a`,
`item := first(9, u16(n))?` infers `u16`, and
`first(1.5, f32(2))?` infers `f32`. The same rule applies to
named inputs and transparent aliases. With `struct Cell value:word`,
`first(.(9), Cell(n))?` infers `Cell`. An integer literal must fit the
receiving domain, even in the unselected arm of a conditional. Only the selected
arm evaluates. Reading a type does not evaluate an index, acquire a loan
or transfer a value. Inputs still evaluate in source order. The checker
verifies the complete call with the actual types and modes.

The same specialization determines the result type in an arithmetic
expression. With `fn second<T>(a b:T) -> value:T = b` and
`item:u16`, `v := second(9, item)? +% 1` binds a `u16`. If
`item` is 65,534, `v` is 65,535 and `v +% 1` is zero. Declaring
`v:word := second(9, item)? +% 1` widens the result of the
`u16` addition. Then `v +% 1` yields 65,536.
[Width and wrapping example](../../core/tests/integration/source_forms/logical_calls/arguments.py)

A consuming input can take a computed value. For example, `xs[i]`
reads a copy under the ordinary indexed access rules and transfers
that copy. It leaves `xs[i]` in place. Passing an existing local or
owned field still requires `move`.

A [call](../SYNTAX.md#read-both-exits-of-a-procedure) can put results
directly into distinct vacant places of the same types. These include
the caller’s outputs at entry, a local just declared and an inferred
binding. A consumed input returned on success, a type conversion,
repeated destinations or a possible backedge still require staging.
Both exits keep their declared ownership obligations.

In a value call, a scalar argument supplies its value at its evaluation
position. Type aliases and parameters preserve that rule. In
`combine(n, ready, bump(edit n ready)?)?`, the first two arguments
retain their earlier values. The edits remain visible to the caller
on either exit of `combine`.

When a later argument can edit an earlier input of type `T`, saving
that value requires a copy. The compiler infers this requirement from
the declared permissions, including forwarded inputs and captured edits.
An unrelated owner passed to the same call can remain borrowed.
An explicit `invoke` supplies the current contents of its frame places
at dispatch.

A field borrow becomes live when its argument is evaluated. In `inspect(&b.x, bump(edit b)?)?`, the second argument cannot edit `b` or `b.x` while `&b.x` is live. An edit confined to a disjoint sibling `b.y` is permitted. To read after a conflicting edit, perform the edit in a separate statement, retain its result and then call `inspect`. [Argument cases](../../core/tests/integration/source_forms/frame_places.py)

```vive
places: word
pub extern c select_vps job id -> present base layers = ff_hsei_select_vps
```

In an importing module, `present, first, last = select_vps(job, id)?`
supplies the two live inputs and binds three results. Each fresh
destination gets the corresponding result type. A definition of
`select_vps` with the same logical signature accepts the same call.
Authorizing the foreign provider requires a grant for its declaring
module. [HEVC bindings](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/h26x/hevc_cbs_sei/state.vive)

Refusal selects the places listed after `!`. A taken input named there
remains at the supplied place. For a single result in the same slot,
`return move msg` and `fail move msg` give the owner back without a
physical move. For example, `fn process(take msg:Packet) -> msg ! msg`
can edit `msg` and return it on either exit. The selected place must
still be live. When a fresh output is live on both
exits, the bound destination receives its refusal value before
propagation. For example, `first, second = pair(x)?` publishes both
destinations on refusal if `pair` declares `-> low high ! low high`.
To name a refusal-only output or select both continuations explicitly,
use a physical call with every frame operand.
[Output ordering, returned borrows and refusal](../../core/tests/integration/source_forms/logical_calls.vive)

A Surface type can spell `ref<T>` as `&T`. The prefix covers the entire
type, so `&Pair<word,word>` denotes `ref<Pair<word,word>>`. In a result,
`&T@source` denotes `ref<T>@source`. Braced and indented declarations use
this spelling in signatures, locals, aliases and fields. The checker and
published interface use the same type, access mode and origin for both
spellings. In an expression, `&place` borrows the place and `a & b`
computes bitwise AND.

In a Surface type annotation, `T[n]` is a fixed array `array<T,n>` and
`T[]` is a shared slice `slice<T>`. A trailing dimension wraps the type
to its left, so `u8[4][2]` is two arrays of four octets. The prefix in
`&u8[4]` borrows the whole array. Nested loans follow their ordinary
storage rules. For example, `&T[]` expands to `ref<slice<T>>`, and
`ref<T>[]` expands to `slice<ref<T>>`. A result
`T[]@source` carries the same loan origin as `slice<T>@source`.
These forms work in aliases, signatures, locals, fields and explicit
type arguments on frame calls. For example, `sizeof<u8[4]>()` and
`sizeof<array<u8,4>>()` both return 4. A count in a call can use
unparenthesized arithmetic such as `u16[Width.len+1]`. For a grouped
count, declare `type Row = u8[(Width.len + 1) * 2]` and use `Row` in the
call. Spaces around operators and parentheses are optional. Each
integer in a count is a single token. Write `u8[12]` for twelve octets
or `u8[1 + 2]` for three. The value `[1 2]` contains two elements.
Aliases and fields in a braced module use the same exact arithmetic.
They can reference a code family visible through file imports. Given
`codes Width = First=3 Last=7` in an imported file,
`pub type Row = u8[(Width.len + Width::First) * 2];` declares 10 octets.

Square brackets on a value select an element or window. If a comma
separates two comparisons and the brackets index a visible place,
field, table, column or scalar bit, the reader keeps both predicates.
For example, `choose(n < cells[0], n > (1))` passes two predicates.
In `row.first<u16[2],word>(n)?`, the brackets belong to a type even
though the receiver is a place. An empty `()` after `>` always selects
the call. Use a type alias if an indexed name would be ambiguous.

A live input of type `ref<T>` can receive a place holding `T`. Elaboration
creates a shared reference for the call. Passing an existing reference reuses
that reference. The checker tracks the resulting loan and its lifetime on
both exits. This lets a collection and an existing read borrow both use the
same length procedure.

### Forward named places and select continuations

In a logical procedure, `let ..result` introduces a vacant local per
field of the visible record type of `result`, in declaration order.
Each name obeys the same scope rules as an explicit `let`. The
compiler substitutes the actual type arguments. This declaration
reads no value and can precede construction of the record. Use
`pack result ..` once the fields are live.

`place` gives a lexical name to a typed place. `place lane = lane0`
binds the entire `lane0` under the name `lane`. `place cursor.pos`
binds `pos`, `place offset = cursor.pos` binds `offset`, and
`place ..cursor` binds every direct field by its declared name.
`place seats(clock devices)` opens just `clock` and `devices`.
An indexed selection such as `place rows[i](low high)` names both
fields of the same selected row. An inferred local declaration can name
fields at the point of binding.
`span(low high) := decode(input)?` initializes `span` and then introduces
`place span.low, span.high`. `..span := decode(input)?` opens every direct
field. The initializer sees the enclosing scope. Each selected name refers
to the field of the resulting place, including when the place holds a loan.

Items separated by commas are introduced in order. A path starts at a typed
root and follows fields and subscripts. A local binding evaluates each
subscript expression once, from left to right, and captures the selected
position. With `type LE16 = bytes<u16le>`, `place x = row.LE16[i + 1]`
selects cell `i + 1`. `place y = row.u16le[2 * i + 1]` selects the
word at byte offset `2 * i + 1`. A procedure header takes an integer
literal or a named word for each subscript. After `place pending = storage[0].mail[slot].preparing`,
assigning to `slot` or shadowing `storage` keeps `pending` attached to the
original owner's selected position. A duplicate name in the current scope is
an error.

Each use, including forwarding by `..`, reads, edits, transfers or borrows
the corresponding place under the ordinary rules for that operation. Bounds
and occupancy checks happen when the place is used. Moving a new collection
into the owner therefore makes the alias refer to the replacement at the
captured position. [Example with both exits](../../core/tests/integration/source_forms/live_fields.vive)

An explicit frame call can forward a contiguous run of same-named places. In `invoke send(header, .., written) ?`, the first and last operands are explicit. The caller supplies each intervening place under the corresponding formal name. Locals and scoped field bindings obey ordinary lexical lookup. `invoke send(..) ?` forwards the entire named frame.

In a logical call or constructor, a single `edit` or `move` marks
consecutive places up to the next comma. For example, `pair(edit a[i].x
b[j].y, mode)?` edits both fields. Each place retains its own evaluation
order, permissions and loan checks. Use commas between computed arguments.

A call result can supply the record, indexed element or window for the next
read. In `total = advance(edit counter)?.value`, the call runs once, with the
usual refusal continuation, and `value` is read from its result on success.
In `digits(counter, advance(edit counter)?.value, counter)?` the first and
last arguments see the counter before and after the edit. A returned view
can supply `lend(data)?[i]` or `lend(data)?[start,count]`. In
`read(&borrow(&row)?.cell)?`, the field loan lasts through the call to
`read` and retains its original backing. The selector uses the permissions
and lifetime of a fresh local bound to the result. [Evaluation, refusal and loans](../../core/tests/integration/source_forms/logical_calls/results.py)

A logical call in an expression can forward any one contiguous run of matching input names. In `next = read(.., width)?`, lookup binds the prefix to the caller's visible places in the callee's input order. With `read(..packet.bounds, width)?`, the same input names select fields of `packet.bounds`. A projected source is a named place followed by zero or more field selectors. The receiving logical signature supplies each forwarded place's edit or move mode. A forwarded shared-reference input borrows its place before the next operand is evaluated. For example, with `data:&buffer<u8>` as the first input, `read(..packet, n)?` supplies `&packet.data`. A place that is already a shared reference passes through unchanged. Explicit operands retain their own modes and evaluation order. The call still publishes its result and refusal payload through the enclosing expression. A standalone logical call with a forwarded range uses this input convention when an explicit operand has an edit, move or borrow marker, or computes a value such as a conversion or nested call.

A caller with qualified inputs can write `read(..left, width)?`.
Each forwarded name selects a member of `left`. A single range
fills the positions left open by explicit inputs. With multiple
ranges, each qualified group supplies its declared number of inputs.
One remaining range can fill the other positions. In
`compare(..a, ..b, ..)?` the group names can differ from the
callee’s qualifiers. The receiver’s member order and access modes
apply. A named override such as `read(..left, x: 0, width)?`
substitutes just that operand. The same alias and occupancy checks
apply to the expanded call. [Example](../../core/examples/page_log.vive)

In a propagated logical call statement with several named results, a
final `..` supplies the success destinations in declaration order. For
`fn pair(val key) -> low high ! low`, both `key.pair(..)?` and
`pair(key, ..)?` bind `low high = pair(key)?`. On refusal `low` receives the published
value and an initialized `high` retains its previous value. A written
destination list supplies all the bindings, including when the call
also forwards inputs. [Result bindings](../../core/tests/integration/source_forms/logical_calls/results.py)

In a logical expression call without a range, a positional prefix can be
followed by named inputs in declaration order. This is the same rule as
for a record constructor. Supply each required input, give each name
once and keep explicit modes such as `dst: edit row`. Only a declared
default can fill an omitted position. For a procedure with inputs
`(seed:word, fee:word=7, scale:word=2)`, `price(seed, scale: 5)?` supplies
7 for `fee` even when the caller has a visible `fee`. A method receiver
supplies the first input. [Named operands and defaults](../../proofs/lean/ViveProofs/Parser/Arguments/Binding.lean) · [Forwarded places](../../proofs/lean/ViveProofs/Parser/Arguments/Order.lean)

Named operands immediately after a range override individual positions. In `request(.., count: limit)?`, the `count` input comes from `limit`. In `Row(1, ..bounds, middle: value, 2)`, the first and last positional operands select the ends of the record. The range fills the fields between them by name from `bounds`, using `value` for `middle`. Each override names one position inside the range, in declaration order. After several fixed input groups, labels for trailing operands can follow the last group’s overrides. The source can omit the overridden field. Explicit operands keep their usual modes and evaluate once at their position. This rule also applies to constructor literals, as in `Row(..0, count: width)`. [Executable cases](../../core/tests/integration/source_forms/logical_calls/arguments.py)

A logical call may repeat a scalar literal. In `port.read(1, ..0, count: n, 2)?`, the receiver and the first and last positional inputs bind as usual. Each intervening input takes the literal `0` except `count`, which takes `n`. Each copy of the literal is typed as if written at that position. For a `val` or `take` input, `..0` may initialize a fresh value using the same type evidence and initialization rules as a typed place. An earlier fresh owner is dropped if a later input refuses before the call. A fill cannot edit or move an existing place. Use a named operand with its mode for that position. [Executable cases](../../core/tests/integration/source_forms/logical_calls/arguments.py)

The projected range `..source ..` in a call or constructor permits a
lexical fallback. `source` must have visible record fields. Each named
override supplies its explicit operand. Otherwise a stored field of that name
takes precedence. A selected nested field supplies the role if the
matching local is absent or opens the same place. If the selected field
and the local name different places, supply a named override. Remaining
roles require a visible place in the caller. Adding a stored field can
change the selected operand. Supply a named `move` for a transfer.

A standalone `f(..)?` also follows the logical input convention if
every parameter is live on entry, neither exit declares a result,
and the range supplies any required edit or move markers. A forwarded
byte can widen to a word. In `advance(.., clock.tick)?`, the caller
reads the field before lending `edit clock` to the worker.

If the caller writes only places and literals and needs an unnamed
destination or an implicit mode on an explicit operand, the range
supplies the whole frame. An unmarked byte window such as
`data[start,count]` remains a frame operand. Standalone `invoke`,
`try` and explicit branch continuations forward the whole physical
frame, including result places. Inside a logical procedure, the same
ordered override rule applies after `..` in a frame call to a visible
procedure. Each named operand must be valid at that frame position.
For example, `if try invoke byte_limits(.., code: status)` binds the
callee's refusal output `code` to `status`. A forwarded live input
takes the visible place of its name or, if absent, its declared default.

In a logical procedure, an expanded frame call without a range can name
its trailing operands. A label naming a vacant destination in a
propagated statement selects the frame call. Supply all destinations
and all required inputs. Each skipped input takes its declared default.
Labels must be unique and in declaration order. Given
`fn read(x:word, scale:word=2) -> value:word ! code:word`,
`if try read(x, value: n, code: reason)` binds the same frame as
`if try read(x, 2, n, reason)` even if `scale` is visible.
A positional frame call still supplies every slot.

A tested receiver call binds its live inputs as a logical call, including
declared defaults. Supply the vacant places after those inputs. You can
name a suffix of these places or forward them with `..`. For a method
with inputs `n, step=2` and exits `-> value ! code`,
`if try meter.read(n, value: first, code: reason)` uses step 2.
`if try meter.read(.., step: 3, value: second)` uses the visible `n`
and binds `second` on success or `code` on refusal.
[Both exits](../../core/tests/integration/source_forms/frame_places.py)

In an indented logical procedure, a standalone operation can separate its places by whitespace. For example, `select.eq tag mode 0 cold hot` has the same operands as `select.eq(tag, mode, 0, cold, hot)`. `select.nz tag mode hot cold` expresses the same eager selection with the nonzero arm first. The whitespace rule also applies to `invoke send header .. written ?`. A selector or byte window stays attached to its place. An explicit successor stays after the last operand. Parentheses group expression arguments and empty argument lists. Static rows apply this syntax to the authored operands before substituting their values.

In a call statement or a `try` condition without parentheses, an unbound `edit` or `move` before a visible place marks that operand alone. For example, `advance edit dst count ?` means `advance(edit dst, count)?`. Keep a label attached to the mode, as in `advance dst:edit total by:n ?`. Write `if try choose move first move second n` to transfer both owners. Keep a borrow attached to its place as `&src`. A visible place named `edit` or `move` remains positional. To introduce a destination with either spelling immediately before an existing place, separate the operands with a written comma, as in `invoke pair(n, edit, saved)?`. [Scoped modes and ownership on both exits](../../core/tests/integration/source_forms/frame_places.py)

In a logical call or constructor, spaces can separate a group of names, literals and paths such as `rows[i].value`. For example, `Point(x y)` initializes two fields, `max(p.x p.y)` reads the larger one and `if try ordered(a b)` tests a call with two operands. Commas separate these groups from other arguments, as in `update(edit dst, x y, count + 1)?`. An operator keeps its expression together, so `max(x -y, 0)` compares the difference with zero. The reader uses the static row syntax after substituting values, so a template can supply an argument mode. The callee’s signature then checks the operand count. [Call examples](../../core/tests/integration/source_forms/logical_calls/arguments.py)

When an ordinary procedure signature is visible in the current module or a direct import, a statement can omit `invoke` if its operands contain a forwarded range or it names the success or refusal continuation. For example, `insert(..) else retained` uses the physical frame, and `if try insert(..)` branches on the actual call outcome. A range inside a borrowed view argument remains part of that expression. An ordinary value call uses its declared input modes and results. The explicit `invoke` form also reaches Core providers whose signatures are unavailable to the logical frontend.

A bare name in a vacant formal position can introduce a local at that call. If a call in a nested block introduces a scalar, its storage begins vacant on every visit to that call, even when another arm assigns the same name. An existing place must satisfy the vacancy requirement on entry. The callee’s signature determines which exits can read the result. Its type comes from the visible frame, including explicitly substituted type arguments. When a generic result type is still undetermined, supply a place type or the type arguments. An anchored result names its caller’s actual root.

An unnamed expression result can reuse its place on reentry when it is unanchored and its type permits forgetting. The caller evaluates the operands and clears the result place before invoking the producer. The checked clear requires all loans from the previous value to have ended.

An anonymous `_` still discards one eligible scalar result. Repeated discards each have their own storage. Core checks which results are live on success and refusal. For example, after `invoke split(input, first, second) else short`, the `short` handler can read `first` only if the callee’s refusal frame includes it.

A statement such as `split(x, high, low)?` also selects its physical frame when every formal is present and at least one is a vacant destination. Its physical operands bind in declaration order, including places published on refusal. A call supplying only live inputs keeps the expression convention. Grouped or hidden physical frames can use `invoke` explicitly.

In a logical procedure, the offset and count in a frame call such as `invoke put(packet[16,keys],packet[at,values -% prefix],revision)?` are word expressions. The caller evaluates the coordinates once in source order under its own arithmetic mode. If a later coordinate edits an earlier input, the earlier value is preserved. A checked expression failure uses the caller's current failure continuation. Core checks the resulting windows before entering the callee. A bounds failure takes the call's refusal edge without transferring its arguments. The same rules apply when a visible callee lets the statement omit `invoke`. [Arithmetic and evaluation order](../../core/tests/integration/source_forms/logical_calls/native_data.py)

Write `for i in ..limit` to count from zero up to the exclusive upper bound `limit`. It expands to `for i in 0..limit`, so `for i in ..0` skips the body. A logical count loop evaluates its bounds once from left to right. In `for j in n..tick(edit n)? +% 1`, suppose `n` is 5 and `tick` increments the slot and returns its old value. The loop captures 5, evaluates the upper bound as 6, and visits index 5 once. The slot `n` holds 6 inside the loop. [Source and native result](../../core/tests/integration/source_forms/logical_calls/scalars.py)

In a logical procedure, `for i, item in rows` captures the length of a named collection or field and visits each index from zero in order. With a typed collection, `for item in rows` leaves the index private. Both forms bind `item := rows[i]` at the start of the iteration. In `for i, item(width pitch) in rows`, the two selected names enter the loop body as aliases of `item.width` and `item.pitch`. Use `for ..item in &rows` to open every direct field of each borrowed item. Changing the copy leaves the collection untouched. A later read sees earlier writes to the collection, and a refused read preserves them.

The binder `for place item in rows` introduces a lexical indexed place, with
`for i, place item in rows` also naming the index. A named collection or field
supplies the extent, and `over start..end` can select a range. The place
captures the iteration index, even when the body later assigns to `i`.
It resolves like `place item = rows[i]` at each read or write, with the same
bounds, projection and permission rules. Empty ranges and skipped accesses
perform no item read. Select fields with `place item(field ...)` or open all
fields with `place ..item`. A place has the type of the indexed expression,
including for method lookup. A byte view supplies a `word` for raw octets
and unsigned cells, or the declared precision for floating cells. A typed
collection such as `buffer<u8>` keeps its element type.

A packed layout on the traversal also determines the place's cell type.
For example, `for place x place y in dst.u24be src.LE16` selects
three bytes in `dst` and two in `src` at each common cell index.
Each place checks its own index multiplication and extent when read
or written, including under wrapping arithmetic. A skipped item performs
neither calculation. The first layout sets the default extent in complete cells.

The item forms `for set item in rows` and `for i, set item in rows` start each
iteration with `item = rows[i]`. Existing aliases of the item or its fields see
the assigned value. The assignment follows the usual scope, type and edit rules.
It may introduce an implicit place. An empty traversal leaves that place as it
was, so a later read still requires a value on every incoming path.

Append `where condition` after the inputs and any bounds to select
iterations. The loop binds the current index and items first, including
opened fields. It evaluates the condition once in that scope and runs
the body when the condition succeeds. For example,

```vive
for i, row place cell in rows dst.u32le where row.active
  cell = row.value
```

A skipped row still supplies its fresh items and assigns its `set` items.
The `place` named `cell` in this example checks the destination only on
a store. The condition has the same effects and refusal behavior as
an ordinary `if`, including tested calls such as `where try find key value`.
The keyword follows the complete traversal header, so an input, index
or endpoint can itself be named `where`.

A traversal can bind several items at the same index. Write one space-separated
list of items and an equally long list of collection paths, as in
`for size stride in shape strides`. An optional `i,` before the items names
the index. The first collection supplies the default extent. A written
`over` interval supplies the extent for all inputs. Each path names a
collection or field, optionally borrowed with `&`. Each packed input uses
its own cell width at the common index.

The loop processes the bindings in order at each index. A bare item
receives a fresh value. A `set` or `place` marker applies to following
items until the next marker. For example, `for x y place z in a b dst`
reads `a` and `b` before the body and checks `dst` at each use of `z`.
A short later collection refuses when its missing element is accessed.
Completed stores and earlier `set` assignments survive refusal. A `place`
keeps the iteration index even if the body changes its named index.
[Executable cases](../../core/tests/integration/source_forms/logical_calls/traversal.py)

Append `over first..limit` to a named collection traversal to visit
absolute indices in that half-open interval. Write `over ..limit` for
a prefix. The bounds are evaluated once, start before limit. An empty
interval accesses no elements. There is no advance check of the whole
interval. A short collection refuses only on reaching a missing item.
For a packed field the index counts cells. The implicit byte offset
cannot wrap, even in a module with wrapping arithmetic.

Use `for item in &rows` or `for i, item in &rows` to bind `item := &rows[i]` instead. The element must be addressable. The ordinary rules for conflicting edits and loan lifetimes apply. Visiting an unoccupied slot refuses. A fresh binder can shadow an outer name. The index, item and root collection must have distinct names. [Native example](../../core/tests/integration/packages/queue/lib.vive)

Use `sizeof<T>()` and `alignof<T>()` for the inline size and alignment
of a type in bytes. Both expressions produce a `word` at specialization.
They accept one type argument and no values. A procedure or constructor
of the same name takes precedence. [Core's layout rules](../../core/spec/SPEC.md#object-layout-and-allocation)
apply even when `T` has no `repr C`. For example, `sizeof<buffer<Row>>()`
measures the descriptor. Use `sizeof<Row>()` for the spacing of inline
rows, and include each allocation separately when accounting for owned
storage. A foreign owner can carry a disposer or other fields outside
the Vive value.

For `rows:slice<bytes>`, `sizeof<bytes>()` gives the inline size of one
row descriptor and `sizeof<slice<bytes>>()` gives the size of `rows`
itself. Neither query counts payload bytes or grants a loan.

The query `all_bits_valid<T>()` follows the same name resolution and
produces a `word` at specialization. It requires a C object representation
and infers `cObject` for the type parameters stored in its fields. It
returns 1 if every field accepts every bit pattern, and 0 if a boolean
or restricted integer occurs anywhere in the object. Typed writes
preserve padding. A positive answer gives no permission to borrow
the object as bytes. [Nested array example](../../core/tests/integration/objects/packets.vive)

On a named `view<T>` or `mutview<T>` place, `rows.stride` is the native object size of `T` in bytes, including padding. On plain `bytes` or `mutbytes`, the stride is 1. On a packed byte view, it is the width of one encoded field in bytes. In each case the stride is constant after type specialization and available before opening the view. A record field named `stride` retains its ordinary meaning. [Borrowing a whole byte region](../../core/std/primitives.md#work-with-strided-rows)

For `src:owner` or `src:&owner`, `for value in src` reads each
word in index order. A transparent alias uses the same element
type and permissions. The allocation remains in place.

For a fixed byte layout such as `for i, value in data.u24be`, the count is `data.len / 3` and the read is `data.u24be[i * 3]`. The index counts complete cells from zero. Write `for value in data.u24be` to leave the index private. Both forms leave a trailing partial cell unread. A declared field with the same name takes precedence over a layout. [Worked example](../../core/tests/integration/source_forms/logical_calls/traversal.py)

In `for i, cell in data.u24be over start..stop`, `i` is the absolute
cell index. The loop evaluates both bounds once. It checks each
selected cell as the loop reaches it, so a break leaves the rest
unread. The [source correspondence check](../../core/tests/integration/tooling/SurfacePrograms.lean)
follows the same bound evaluation, index and read on both exits.

An advancing field write also captures the cursor before it evaluates the value. If `pos` is 1, `write lane[edit pos] u8(tick(edit pos)?)` writes byte 1 at offset 1, then advances the saved cursor to 2. The edit inside `tick` precedes the write. [Native case](../../core/tests/integration/source_forms/logical_calls/scalars.py)

### Update places and branch on a condition

In a logical procedure, assignment to a fresh name introduces a procedure-local place. A word expression gives it type `word`. A call result gives it the type from the resolved signature. An explicit `let` introduces a lexical binding. Its initializer sees the surrounding names. For example, in a nested scope, `let x:word = tick(edit x)?` edits the outer `x` before binding the returned value to the inner `x`.

A tuple assignment evaluates its right-hand sides before publishing its destinations. Chained assignment, such as `left = right = step(x)?`, evaluates its expression once. On success it copies the same value to each place from right to left. In a logical procedure, the rightmost typed destination supplies the type for new places. If all names are new, the expression supplies the type. A physical procedure declares its destinations before the chain. On refusal the chain performs no writes. Edits the callee made to explicit arguments remain visible. A bound fallible call such as `first, second = pair(x)?` publishes a declared error output into the corresponding caller destination before propagating refusal. `return` and `fail` select the physical continuation. On a value return the named outputs receive the supplied values. A fallible assignment may use `or return value` to recover locally.

A comma-separated assignment can mix local names and nested record fields.
In `limits.low, limits.high = ..source`, the last field names select
`source.low` and `source.high`. A `:=` binding introduces new names.
To assign several fields of an indexed element, name the resident in an
[edit block](#edit-one-indexed-resident) and assign its fields there.

Within a multiple assignment or binding, a single expression can use
`each [a b]` to supply one operand per destination. For example,
`x y := f32.from_bits(each [a b])?` expands to
`x y := f32.from_bits(a)?, f32.from_bits(b)?`. The cells are unsigned
integer literals or names with optional field selectors. Write the marker
and its bracketed cells on one line with a space before `[` and between
cells. Each column has as many cells as there are destinations. Multiple
columns pair their cells by position. The ordinary tuple rules govern
evaluation, refusal and publication.

`all [a b c]` and `any [a b c]` test cells of a column from left
to right. A space separates the keyword from the column. A shared
field path and comparison apply to every cell. For instance,
`all [a b c].state == Link::Ready` tests whether all three links are ready.
The path can end with a receiver call taking no explicit arguments,
as in `any [first second].advance()? == first`. Each call uses ordinary
method resolution and the written propagation marker. A comparison
takes a signed integer literal, a code member or a name with optional
field selectors. Names resolve in the enclosing scope. A cell, field
or method result can supply the condition directly.

The first false condition decides `all`. The first true condition
decides `any`. Each visited subject is evaluated before its bound.
An edit during a method call is visible to that comparison and to
subsequent calls and comparisons. A refusal propagates when its
operand is reached. A later indexed place or method is evaluated
only if the preceding tests leave the answer open.

The result is zero or one. Negation applies to the whole test.
`!any [x y] == 7` means both values differ from 7.
The test ends before a comma separating arguments or a result rule’s `=>`.
A following `&&` or `||` belongs to the surrounding expression.
For other operators, enclose the complete test in parentheses,
as in `1 + (any [a b c])`. Places named `all` and `any` retain their
usual index and window syntax, such as `all[i]` and `any[start, count]`.
[Example](../../core/tests/integration/source_forms/column_predicates.vive) ·
[Method and bound](../../core/tests/integration/source_forms/column_methods.vive) ·
[Expansion proof](../../proofs/lean/ViveProofs/Parser/Layout/ColumnTest.lean)

A known-width result list may use one `..literal` or `..source` between its explicit prefix and suffix. This applies to tuple assignments and bindings, value returns on either continuation, and match arms returning values. The omitted width is the destination count minus the number of explicit values. A record place supplies the field named by each omitted destination. For example, `first, second, old = ..pair, first` stages `pair.first`, `pair.second` and the prior value of `first` before publishing the tuple. Each field expression has its usual copy requirements. A scalar literal supplies every omitted position, with the same typing and rounding as in a record constructor. `..0` initializes a typed zero. In a list that already has the declared width, multiple `..0` initializers each occupy one position. Expansion precedes ordinary operand evaluation, including refusal and snapshot handling.

The final group of named success results can have a signed integer literal as its initializer. The literal must fit each integer type in that group. At least one preceding group supplies the required prefix. An explicit success exit can supply the required prefix and any number of values from the final group. Each omitted trailing value takes the declared initializer. For `-> kind:word, width flags:word=0`, `return 7 32` supplies `7 32 0`. A full tuple supplies every value directly. A scalar call can supply a single required value. A tuple call forwards its whole result. A bare `return` publishes the assigned places and a refusal follows the declared failure exit. The initializer belongs to the procedure body. Its callers bind the complete result list.

To migrate a decoder with repeated zero detail fields, give the final group its zero at the declaration. In the example below, `return 5, 0, 0` or `return 5, ..0` becomes `return 5`. The full return on the other path still names both details.

```vive
places: word
fn decode tag -> kind, width flags=0
  if tag == 1 return 5
  return 7 32 1
```

Separate the required prefix and the initialized group with a comma. A type annotation also ends a group, so `kind:word width flags=0` has the same boundary. Use `..0` at the site when it initializes a typed aggregate. A constructor can group related fields into a nominal result when the caller works with that type.

For one destination, `count := ..row` infers the type of `row.count`.
`count = ..row` uses the destination type, or `word` for a fresh name,
as it would in a longer destination list.

Inside an indented logical body, a newline within parentheses separates
tokens in the same statement. Nested groups can continue across several
physical lines. The next statement follows the indentation at the start
of the logical row. Its end is the first newline after all parentheses
close. Strings and comments keep their ordinary lexical meaning.

In either layout of a logical procedure, simple result names can form
a space-separated group, as in its header. `first second = pair(x)?`
writes both results. In a braced body, `first second := pair(x 3)?;`
binds two block-local results from two inputs. Commas also separate names
and arguments.
An assignment or binding can use the same positional cells as a call
on its right side. `first second = second first` swaps two values.
Existing destinations keep their types. Copying a record and replacing
its previous value require `copy` and `forget`, respectively.
The same groups work in explicit returns on either exit, as in
`return 1 row.low row.high` and `fail start stop, length - start`.
If the first destination is a statement keyword, use commas throughout
its list, as in `read, write = flags(x)?`.

For one local in a logical or physical procedure, `x:T := expression` supplies
the same type and lexical scope as `let x:T = expression`. The
initializer can read an outer `x`. End a label's line at the colon
before a fresh binding. On one line, `label: x := value` binds a
local named `label` with type `x`.

For several locals, `a b:T := expression` and `let a b:T = expression`
evaluate one initializer in the enclosing scope and bind `a` to its
value. Each remaining name receives a copy of `a`. The initializer
must supply one value, and its type must permit copying. An explicit
`let` can declare additional groups after a comma.

An integer input or call result can widen to a declared type that
admits every value of its domain. To narrow a `word` to a `u32`, use
`x y:u32 := u32(n)?` or `x y:u32 := u32(read(n)?)?`. The initializer
checks the conversion once. On refusal neither local is initialized.
[Typed call example](../../core/tests/integration/source_forms/logical_calls/declarations.py)

In a logical procedure, `a b := p(x)?` binds both results in the
current lexical scope. In `a b := u16(x), u32(y)`, the expressions
supply the types. They evaluate from left to right with the enclosing
names still in scope. Each result gets a fresh place, subject to the
usual rules for moves, loans and cleanup. Duplicate names in the
same block are an error. [Example](../SYNTAX.md#read-both-exits-of-a-procedure)

A returned tuple reads scalar operands in order and stages their values before publication. Suppose `pos` is 5 and `bump(edit pos)` returns its old value, then increments it. `return pos, bump(edit pos)?, pos` returns `(5, 5, 6)`, including when the first result is named `pos`. A private temporary holding a scalar call result is vacated when its value has been published, so the result place can be used again in the next loop iteration. [Tuple and nested-call cases](../../core/tests/integration/source_forms/logical_calls/results.py)

Borrowed results open directly in their destination slots. If a later operand of the same return propagates refusal, cleanup drops the earlier grants in reverse order, except those kept by the failure exit. An explicit recovery handler controls its own cleanup. Returning a result already in its named slot keeps the existing grant. For example, `return src[..cut], src[cut..]` lends two windows of `src` on success and leaves both result slots vacant on implicit refusal. [Borrowed results](#vc-005)

In a logical expression, `if test then a else b` evaluates the test once and evaluates only the selected arm. It may appear inside arithmetic, another condition or a call argument. A computed operand takes its usual propagation edge on refusal. Parentheses make the extent of the else arm explicit in larger expressions. Short-circuit guards, indented matches, word ranges and borrowed byte iteration use the same Core control flow. A default match case is written `_ =>`.

Both arms must fit the destination type. Without one, integer choices follow the same domain rule as `min` and `max`. A typed arm that admits negative values selects the common integer domain. If both arms are integer literals and either is negative, their domain is `i64`. Other integer choices produce a word. A floating choice preserves the arms' common precision and gives a decimal literal that precision. Selecting a float needs no ambient grant. For example, if `x` is an `i8`, `pick := if ready then x else -2` binds an `i8`. [Conditional cases](../../core/tests/integration/source_forms/logical_calls/scalars.py)

A membership test evaluates the subject once and accepts an integer literal list, an integer interval or a quoted byte set. For a signed subject, each list member must fit its integer representation, as in ordinary equality. An unsigned subject cannot be compared to a negative member. The list treats `-0` as zero in either case. For an `i8`, `x in [-128 0 127]` covers both endpoints and zero. In a list separated by spaces, keep the minus sign next to its digits. `x in lo..hi` tests `lo ≤ x < hi`. `x in lo..=hi` tests `lo ≤ x ≤ hi`, including a single value when the endpoints are equal. Both forms evaluate `x`, `lo`, then `hi` and use the usual integer comparisons at each end. A reversed interval (`hi < lo`) rejects every value. For example, `tag in "WH"` accepts byte 87 or 72. Quoted sets contain the individual decoded bytes, including UTF-8 bytes and escapes. Repeated bytes have the same effect as a single occurrence. The empty set rejects every word, and a subject above 255 cannot match any byte set.

A post-test loop uses `repeat` and `until predicate`. `repeat n` runs a counted loop.

An owning result may construct a named variant, as in `return Occupied(move entry, move value)`. A tuple of scalar expressions introduces its new word destinations at procedure scope. Both sides of a branch can therefore initialize the same pair. The checker requires each later read to be initialized on every incoming path. A call returning several values supplies their types from its signature.

An indented condition can end with a single control transfer on the same line.
For example, `if size == 0 continue` advances the enclosing loop and
`if pos == limit break` exits it. The condition is evaluated once. The same
form accepts `goto label`, `return` and `fail` with their ordinary operands
and targets. A condition with a multiline body requires that body to start
at the indentation of a child statement.

Use `then` to put one complete statement in the branch. For example,
`if enabled then rows[i].total +%= delta` reads the index and updates
the element only when enabled. The statement has the same scope,
evaluation order and refusal behavior as a one-statement indented block.
A following `else` or `else if` starts at the same indentation as `if`.
An `else` on the same line belongs to a value expression or to a
refusal edge, as in `if ready then invoke save(x) else refused`.
On the next line, write `else` followed by one statement, such as
`else data[pos] = value`. Each arm can also have its own indented block.
Use an indented body if the child needs its own block.
[Statement grammar](../../proofs/lean/ViveProofs/Parser/Layout/Emission/InlineSyntax.lean)

An operation can supply the condition of an `if`, `while` or `until` with `try`. For example, `while try invoke map_drain_next(..)` enters the body with the returned key and value. On refusal it exits the loop with the drain in its declared state. `if try slots.has(cells, pos)` takes the occupied branch on success and the vacant branch on refusal. Indented conditions can use the same space-delimited operands as operation statements. In `if try adjust count input next then add sum next ?`, the call binds `next` before the inline body reads it. Prefixing the test with `!try` selects the refusal branch. For example, `if !try reserve(..) return Allocation` returns on refusal and continues with the success outputs after the condition. An indented body can use the declared refusal outputs and returned owners. A tested receiver call evaluates its live inputs as in the corresponding propagated call. The caller supplies vacant places after the inputs in declaration order. For example, `if try queue.push_reserved(move item)` enters the body when the queue accepts the item. On refusal the declared `! item` keeps it in the caller's place. A refusal while computing an operand propagates to the enclosing handler. Each condition executes its operation once. The Core checker validates both continuations and their live places. An explicit fault keeps its ordinary unwind behavior.

A logical statement match over an integer or a byte view requires at least one arm. The final `_` arm is optional. When the selector misses all arms, execution continues after the match with its current places. A result must be live on every path that reads it. A byte match accepts exact quoted byte strings. Matching includes the length and every byte, including embedded zeroes. The first equal arm executes. Empty views match `""`. The view may be mutable. Word and byte matches can give several literals the same arm.

A single expression arm returns its result from the enclosing procedure, even if the expression is a call with no result. An assignment, transfer, explicit `invoke` or `guard` in an arm is a statement. For example, `Tag => invoke save(edit item)?` continues after the match on success and propagates refusal. An indented arm body can write `save(edit item)?` on its own line with the same effect.

A guard can test several predicates in order, as in `guard start <= end, end <= src.len else short`. The first false predicate takes the named refusal edge. Effects from earlier predicates remain observable. A failure while evaluating a predicate follows its own continuation. For example, `2 | 5 | 6 => 1` selects one result for three color-space identifiers, and `"Blob" | "Boolean" => 1` classifies either type name. The subject is evaluated once, the first matching arm runs once, and the default occupies its own arm.

A signed integer condition uses the declared type's comparison with zero. `if n`, `while n` and `guard n` test `n != 0`. The negated form `!n` tests `n == 0`. Each reached operand is evaluated once.

A frame guard tests a word predicate. `guard i < limit;` takes the procedure’s error exit when the test fails. `guard i < limit else exhausted;` sends failure to a local label. `guard i < limit -> inside, exhausted;` names both successors. In all three forms the operands are evaluated once. Checked assignment publishes its destination after the right-hand side succeeds, including when the destination occurs in the expression.

### Select word arithmetic and floating precision

The declaration `defaults Type mode` has the same effect as `places: Type`
followed by `arithmetic mode`. For example, `defaults Count wrapping` uses
the type `Count` for unannotated places and wrapping word arithmetic in
subsequent logical bodies. The mode may include `ambient`. Each setting
has the same scope and precedence as its separate declaration, including
within a declaration family.

The declaration `defaults ..Name args mode` instantiates the named family
with its ordinary arguments and selects `mode` for the following declarations.
For example, `defaults ..Counters word wrapping` applies `instantiate Counters word`
followed by `arithmetic wrapping`. Procedures in the family use the modes
at their definition sites. The final mode may include `ambient`.

When the first declaration in a family is `defaults T mode`, its caller can
omit the mode. For example, a family `Counters T` beginning with `defaults T
wrapping` gives `defaults ..Counters word` the same effect as `defaults
..Counters word wrapping`. The family supplies this default from its leading
declaration after substituting the arguments. An explicit suffix selects the
caller's mode. In a bare argument list, a complete trailing mode takes
precedence over optional operands. To pass an optional argument named
`wrapping`, write `defaults ..Name(wrapping)`. An attached member such as
`Method::wrapping` is one operand. Plain `instantiate` restores the mode
in effect before the instance. [Source examples](../../core/tests/integration/source_forms/logical_calls/families.py)

Logical procedures use checked word arithmetic by default. A file can select `arithmetic wrapping` or `arithmetic checked` for subsequent logical procedure bodies. The setting applies to unary minus, addition, subtraction, multiplication and shifts, including compound assignments. Wrapping operations use unsigned 64-bit results modulo 2⁶⁴ and take the shift count modulo 64. The explicit wrapping operator forms retain their meaning in either setting. Division by zero, byte bounds, call outcomes and ownership keep their existing checking rules. An imported procedure follows the setting in its own source file.

An indented or braced logical procedure can update a writable local, field, indexed element or field of an element with a numeric operator. For example, `total *= scale + 1;` in a braced procedure multiplies `total` by the entire sum. It evaluates the indices once from left to right, reads the selected value, evaluates the right operand, then writes the result at the saved indices under the ordinary type and arithmetic rules. A refused read skips the right operand. Refusal preserves earlier effects and does not publish the replacement. Whitespace calls begin with a named operation and separate operands. In a static body, `invoke {op} {value} out ?` substitutes the target and operand before call resolution. [Update grammar](../../proofs/lean/ViveProofs/Parser/Layout/Emission/Update.lean)

The statements `place++` and `place--` apply the compound assignment
`place += 1` and `place -= 1`, respectively. The two signs are adjacent.
Each statement evaluates the place once and uses the current arithmetic mode.

A call assignment such as `slots[i] .= advance(step)?` saves the indices and supplies the selected value as the first argument of the direct call. It assigns the result back to that place on success. Edits made while evaluating later arguments survive a refusal. [Source locations for saved indices and operands](../../proofs/lean/ViveProofs/Parser/Layout/Updates.lean)

A header can pin the body to `[checked]` or `[wrapping]` immediately after its name, type parameters and optional `cold`. For example, `fn next [wrapping] (n:word) -> r:word = n + 1` returns zero for the largest word. The override applies to that procedure, including its lexical closures, and leaves subsequent procedures alone. It has no ABI effect. The [batch editor](../EDITING.md) preserves the resolved mode when moving a procedure between files.

A logical frame can use `+`, `-`, `*`, `/` and unary `-` on places declared `f32` or `f64`. Both binary operands have the same precision. Each operation evaluates at that precision, including intermediate results. Write `sqrt(x)` for the square root and `fma(a, b, c)` to compute the exact product of `a` and `b` plus `c` with one rounding. Each argument is evaluated once from left to right. The inputs and result have one floating precision. Decimal operands take that precision, or default to `f64` if no operand or receiving place specifies it. A visible procedure or constructor takes precedence. Assignment between floating places copies the bit pattern, including the sign of zero. The `.bits` property on a floating place returns its representation as a word. For an unsigned word, the numeric constructor invokes the conversion for its lexical arithmetic policy. A floating value may be returned directly, including from a single-expression body. A tuple assigned to declared floating places snapshots its right-hand operands before publishing. In a private `<T:float>` family, arithmetic on `T`-typed places is checked at both binary32 and binary64 precision. At a generic call, another argument or the destination can fix a parameter to a concrete floating type. A closed floating expression supplied for that parameter takes the inferred precision.

A braced or indented `with ambient` block uses the native thread’s floating-point environment for `sqrt`, `fma`, binary `+`, `-`, `*`, `/` and the six comparisons on concrete `f32` or `f64` operands. Grant ambient authority to the file that contains the block. Each operator invokes a private leaf in source expression order. Nested control flow inherits the mode. Leaving the block restores the enclosing mode, and calls use the callee’s lexical mode. Conversions, unary negation, explicit `fp.*` and integer arithmetic each follow their own operation rules. Disable contraction in the target compiler when separate rounding matters. [Operators and grant](../../core/design/ieee/README.md) · [Nested example](../../core/tests/integration/ambient_f32/policy.vive)

`f32(x)` and `f64(x)` convert the value of a word, fixed integer, integer range or concrete float. A transparent alias of the destination precision also names the conversion. A visible procedure takes precedence. The source integer type determines its signedness. Converting to the same floating precision copies every bit. A decimal literal in the operand position rounds directly at the requested precision during compilation. Other operands are evaluated once at their own type. Ordinary conversion rounds to nearest with ties to even, including the magnitude of the most negative signed integer. Under ambient policy a runtime conversion between different types invokes the corresponding native leaf with the module's grant and observes the current floating environment. [Typed conversions](../../core/tests/integration/ieee_bits/check.py)

The built-in `min` and `max` accept two or more operands. Each call with
additional operands expands from the left. For example, `min(a b c d)`
expands to `min(min(min(a b), c), d)`. Each binary call uses the ordinary
promotion and selection rules below. A refusal stops evaluation before
the next operand. A visible procedure takes its declared arguments.

For integers, `min(a,b)` and `max(a,b)` evaluate both operands
once, in source order. If either operand has a type that admits
negative values, use the common domain of an integer comparison.
Here a bare literal must fit the typed operand’s domain. Two integer
literals use `i64` if either is negative. The result can
widen to fit a destination as in an ordinary assignment. If both
types admit only nonnegative values, select in the word domain.
A fixed integer destination can receive the result directly when its
domain contains each operand’s entire domain or the value of a bare
literal. Without such a destination the result is a word. A checked
field initializer converts that word and refuses if it does not fit.
A visible procedure with the same name takes precedence.

In ambient arithmetic the two-operand `min(a,b)` and `max(a,b)` also accept a pair of the same concrete floating precision. Each operand is evaluated once in source order. The minimum selects `b` exactly when `b < a`, and the maximum selects `b` exactly when `a < b`. Equal operands (including opposite signed zeros) and unordered operands (including either quiet or signaling NaN) select the first operand's exact bits. The corresponding private ambient leaves are `f32.min_first`, `f32.max_first`, `f64.min_first` and `f64.max_first`. Their comparisons observe the caller's environment, including sticky exception flags. A visible callable of the same name wins. [Signed zeros, NaN payloads and flags](../../core/tests/integration/ambient_f32/wide.c)

Append `ambient` to a file's word policy to select the same floating
operators for subsequent logical bodies. The complete policies are
`arithmetic checked`, `arithmetic wrapping`, `arithmetic checked ambient`
and `arithmetic wrapping ambient`. A procedure pin such as
`[wrapping ambient]` sets both choices for that body and its lexical
closures. Use `[checked]` or `[wrapping]` to select ordinary floating
arithmetic in a procedure, or write another file directive to change
the policy for subsequent procedures. A declaration family uses its
defining policy, and its caller resumes the prior policy after the
instantiation. A fragment uses its expansion site's policy. The editor
pins the complete policy when moving a procedure between files. The
native grant still belongs to the module that emits the ambient operation.
[Family example](../../core/tests/integration/packages/ambient/formulas.vive)

In a logical expression, write a floating decimal with a fractional part or exponent, such as `0.98` or `5.89e-3`. A floating destination, operand or parameter selects the precision. An unannotated floating decimal local defaults to `f64`. A whole base-ten literal also takes a concrete `f32` or `f64` precision from its target, peer operand, known parameter or typed column. Hexadecimal words and arithmetic with only integer operands follow the integer rules. An ambient formula uses its declared precision even for a whole base-ten literal. The compiler rounds the exact decimal once at that precision to nearest with ties to even. Underflow is gradual, overflow yields signed infinity and `-0.0` preserves its sign. The native caller’s rounding mode applies to subsequent ambient operations. [Floating literals](../../core/design/ieee/README.md) · [Literal cases](../../core/tests/integration/ieee_bits/check.py)

Use `static(expr)` in a logical procedure to evaluate a floating
expression at compile time. Use whole or fractional decimal literals,
parentheses, unary minus, binary `+`, `-`, `*` and `/`, `sqrt(x)` and
`fma(a, b, c)`. Each literal or operation rounds to the context's
precision, nearest with ties to even. A fused multiply-add rounds once.
For example, `static(7 / 2)` yields 3.5 and `static(sqrt(2))` yields
the nearest value to the square root of two. The expression
`static((16777216 + 1) - 16777216)` yields zero in `f32` and one in
`f64`. The expression cannot read a variable or invoke a declared
procedure or constructor. A visible declaration named `static`, `sqrt`
or `fma` takes precedence.
The result has the same native behavior as a literal. It raises no
host floating-point exceptions and adds no rounding-mode requirement.
Ordinary and ambient operations around it retain their own policies.

### Construct a native object at its address

With a [region grant](../../core/design/packages.md#keep-one-value-at-a-stable-address),
`extern region … = initialize via producer` constructs the result at
the supplied address. The producer borrows one seed and returns a
fresh mobile value with an implicit disposer. The location must be
vacant, exclusive and disjoint from the seed. Success returns the
disposer. On refusal or fault there is no resident to dispose of.

### Edit a native object at its address

`edit region<T>[address] as item -> result?` evaluates the address once.
The caller grants exclusive access to an initialized, aligned `T` for the
duration of the block. The declaring module must have a native region grant.
The compiler lifts the body to a worker taking `edit item:T` and the
enclosing places it uses. A private `extern region … = edit via` adapter
passes the original storage pointer to that worker. Named outputs, captures
and refusals follow the indexed edit rules. The original owner retains
its payload across both ordinary exits. A terminal fault destroys
the live payload and installs an empty value at the same address
before the fault propagates. A worker that can fault requires a
[structural empty value](../../core/design/packages.md#edit-a-live-resident).

Write `-> ..?` to send an explicit success return through the enclosing
procedure's return slots and run its normal exit cleanup. Falling through
the body continues after the block. A refusal follows `?` or the named
`else` label. A nested `-> ..?` forwards into the immediately enclosing
worker, whose own result form determines whether the next caller returns.
An enclosing place passed as a capture must be initialized before the call.
Use a named result for a fresh value. [Live pin example](../../core/tests/integration/packages/native_services/client.vive)

### Edit one indexed resident

The head `edit rows[i] as item -> score?` applies a lexical function
to the selected item. The collection supplies its element type. Name the
whole item with `as item`, its direct fields with `as ..item`, or selected
fields with `as item(a b)`. Write named outputs after `->` if the call has
results. Referenced enclosing places are captured as in a local function.
Direct paths and aliases into the same disjoint sibling of an enclosing
record share one capture. A fragment-local name, including a name with
a static suffix, can bind the resident. The name stays private to that
expansion. Field visibility and the ordinary edit permissions still apply.

Evaluate the index once before dispatch. A missing, vacant or out-of-range
position refuses before the function runs. `return` in the body supplies
the named outputs to the caller, which continues after the block. A refusal,
including `fail` in the body, follows the `?` or `else label` in the head.
The resident and live captures retain completed edits on both exits. Fresh
outputs become available on success. The ordinary
[indexed editor](../../core/spec/SPEC.md#editing-and-forwarding-a-mutable-child)
checks the places and exits. [Syntax](../SYNTAX.md#update-a-stored-record)
and [checked example](../../core/tests/integration/source_forms/logical_calls/places.py).

### Open records and borrow their fields

An ordinary private record can name a sibling file that implements additional operations on its fields. In `row.vive`, write `private record Row open in edit-row.vive value:word`. In `edit-row.vive`, use `pub imports row` to give callers the original API and add operations that construct, open or edit `Row`. Importing `row.vive` alone loads just the original implementation. The grant applies to declarations authored in the named sibling of the same package, including a local anchored position, when the record is in the compilation scope. It imports neither file. Imported declaration families, clients of either file and equally named files elsewhere retain ordinary caller permissions. The stem must be a `CORE-NAME`. [Package example](../../core/tests/integration/packages/import_files.py) · [Core visibility rules](../../core/spec/SPEC.md#named-frames-and-private-representations)

To share a private procedure with one sibling, add `open in` after
the procedure name and any type parameters. For example, `row.vive`
can declare `private adjust open in edit-row.vive x:word -> y:word = x +% 1`.
To call `adjust(x)?`, the sibling must import `row.vive` directly
or transitively. The two headers must originate in the named files.
An ordinary local or public binding takes precedence. If the lookup
needs a grant and two imported helpers grant the same name, the
call is ambiguous.

A record or resource header with no fields or permissions may introduce an indented block. Keep layout and origin modifiers on the header. Each field line must contain one or more complete typed groups. Any `derive` clause occupies the last line of the block. The next unindented declaration ends the block. A declaration keyword at the start of a field line must carry its own type, as in `record:word`. Field order, permissions and layout are the same as if the lines appeared in order on one header.

A `struct` declares a public ordinary product with `repr C` and
`derive copy forget`. It accepts the same field groups, type parameters
and optional alignment as the corresponding record. Omit an explicit
`derive` clause. Each field must admit both permissions and the C layout.
In a braced value module, write `pub struct`. The expanded record
determines the type, layout, calling convention and archived header.

An ordinary logical `record` or `struct` can give a field group a signed
integer or an integer-valued built-in scalar member as its default.
The value must fit the resolved type of every field in
the group, following the rule for an input default. A generic record
must resolve every defaulted field to a known integer domain at the
declaration. Given `type Narrow<T> = i8`, `delta:Narrow<T> = -1` has
the signed eight-bit domain. A field of unconstrained type `T` needs a
caller-supplied value. For example, with
`struct Span first:word stride:word=1 count:word`, write
`Span(start, count: n)` to supply the required fields and use a unit
stride. A positional prefix can precede named fields in declaration
order, even when every field is required. Every field left out must
have a default. `T()` and contextual
`.()` work when every field has a default.

With `T(..)`, a visible place takes precedence over the declared default.
An uninitialized, moved or ill-typed visible place is still an error.
`T(..row)` takes its values from `row`, and `T(..0)` supplies explicit
zeros. An imported source header carries the defaults, so the caller
supplies the chosen values when constructing the ordinary record.

In a logical `struct`, the declaring file's preceding `places: T`
supplies the type of an unannotated final field group on the header or
an indented line. For example, with `places: word`, `struct Span tag:u8
base count` expands as `struct Span tag:u8 base count:word`. An explicit
annotation supplies the type of its whole group. Named defaults in
`signature:` and `places name:T` apply to procedures only.

A place record can share an explicit type across consecutive fields. In `record Address repr C base count next:word tag:u8`, the first three fields are words in the order written. The same form works in resource declarations. It uses no place defaults and preserves constructor arguments and native layout. In a braced frame declaration, write `base count next:word;` as one group. Every semicolon ends a typed group. Leading `read` and `order` markers apply to every field in that group. A readable field of an imported private type is also readable through an indexed element. Such a projection preserves the declared type arguments and grants no right to write, construct or unpack the record. After the first bare field name, a marker or layout keyword such as `read` or `paired` names another field in the group. At the start of a group, annotate such a field directly. A field named `derive` always needs its own annotation. A field named `else` can be read as `page.else` or borrowed as `&page.else`, including within a longer path. [Core field names and grouping](../../core/spec/SPEC.md#records-and-recursive-storage)

In an indented logical `struct` or its single-line form, `..Fields:u8` declares a group of byte fields at that position. Name an earlier or imported static table or code family and supply the type. The labels come from the first table column or the family’s member names, in declaration order. The collection must be unambiguous and each label must be a valid field name. Ordinary field markers, scope and uniqueness rules apply. Reordering the labels changes both the positional constructor and the native layout. [Pixel encoder](../../core/examples/byte_pixels.vive)

A typed child in a place record may name projections of its direct fields. In `struct Page bounds(start limit):Span tag:u8`, `page.limit` and `page.bounds.limit` identify the same storage. Write `bounds(*):Span` to select every field stored directly in `Span`. Adding a field to `Span` then adds a selected name to `Page` and can conflict with another name there. Use an explicit list when the parent should expose a fixed set of names. The named child must resolve to a product that declares each listed field. The selected names must be unique across the parent's stored fields and selections, including unused selections. Reads, edits and escaping loans use the full path, including through an indexed parent. Constructing or enumerating a `Page` uses the stored fields `bounds` and `tag` in declaration order. When a call or constructor takes `..page` as its source, a target input named `limit` selects `page.bounds.limit`. A package that imports a public parent sees its selected fields. Changing the selection can require checking the caller again even if the native layout is unchanged. [Package case](../../core/tests/integration/packages/import_types.py) · [Executable cases](../../core/tests/integration/source_forms/logical_calls/members.py)

A borrow can be bound or returned as a value. In `needle = &key`, the frontend infers the reference type from the local place. In `return &visit.key`, the declared result supplies the reference type and the Core checker verifies its loan origin. A field read such as `tag = bucket.hash` reads the scalar value. A writable field can receive that value directly. For example, `p.serial = other.serial` reads through `other:ref<Packet>` and updates `edit p:Packet`. To assign a borrow such as `dst.loan = &src.value` to an anchored record, the source must satisfy the field’s declared origin. Field visibility and the right to duplicate the value come from the record declaration. An explicit local reference type can supply the field type when the declaration lives in an imported module. A private record anchored to an immutable view can own several positions on that exact view alongside ordinary stored state. The checker validates each field’s origin on both construction and destructuring.

When a destination has scalar type `T` and the source has type
`ref<T>`, an assignment copies the value of the referent and retains
the reference. For example, `fn read(src:&i16): i16 = src` returns
a signed integer. An integer local, logical result or read-only argument
can widen the copied value when its domain contains every value of `T`.
An explicit conversion such as `u8(src)?` checks the copied value.
A reference parameter receives the original loan.
An ordinary scalar input `n:i16` can lend `&n` to `read`.
Creating the shared reference preserves the value of `n`.
The address of that scalar input cannot escape as a borrowed result.

The same conversion rules apply when a logical call produces one fresh
integer reference on success and leaves its slot vacant on refusal.
For a call returning `&i16`, `r := get(&box)?` binds the reference.
`x:i32 := get(&box)?` copies and widens the integer. An assignment
to a record field uses the field's declared type.
[Native and source checks](../../core/tests/integration/source_forms/logical_calls/arguments.py)

If `key` is already a shared `ref<T>`, `&key` reborrows the same
`T`. The new reference retains `key` as its immediate parent.
It neither copies `T` nor takes ownership of the original reference.
A branch can assign `&left` or `&right` to a common reference
while both parents stay live.

A public alias can refer to a record declared in a transitively imported file. Field lookup follows the alias to the defining record in the caller’s import closure. The package loader uses the same scope when replaying the retained declaration. [Import cases](../../core/tests/integration/packages/interop_codes.py)

A typed view supports nested paths such as `rows[i].entries[j].stamp`. On a read, each enclosing element is read before the next index. If an inner index can edit that element, the selected value comes from its earlier snapshot. On a write such as `rows[i].entries[j].stamp = next`, evaluate every destination index once from left to right, then evaluate the right-hand side. The compiler checks the current row and writes only the selected endpoint. Each index must be in bounds and the complete row must have a valid representation, including its sibling fields. A failed operand or check skips the store. Earlier operand effects remain visible. Allowing the same index on both sides preserves the result of the earlier read. [Projection examples](../../core/tests/integration/object_views/README.md) · [Core rules](../../core/spec/SPEC.md#vc-007)

Import `view_sort.vive` and call `view_sort_unstable(edit rows)?` to order a borrowed `mutview<T>` by its declared comparison. Swaps exchange whole values in place. A refusal can occur after earlier swaps. [Storage rules](../../core/spec/SPEC.md#vc-007) · [Example](../../core/tests/integration/object_views/access.vive)

An inline array supports `batch.entries[i].row.on = batch.entries[j].row.on`. The destination index precedes the right-hand side. The checked update reads and copies the element, releases its read loan, edits the field and exchanges the value with the resident. Copy and forget permissions are required. `batch.entries[i] = item` leaves a copyable local live. `batch.entries[i] = move item` transfers it. [Indexed array cases](../../core/tests/integration/object_views/README.md)

A logical buffer element supports the same field paths through a checked callback. In `groups[index].samples[i] = mark_group(edit groups, edit index)?` the two indices are evaluated before the call. The editor opens the current resident at the saved index, checks the inner index and writes the selected sample. Other changes the call made to the group persist. On a read, evaluating an inner index that edits the group uses a snapshot of the enclosing array. A stored buffer field can be reached through its owning record. [Buffer examples](../../core/tests/integration/objects/storage.vive) · [Callback rules](../../core/spec/SPEC.md#vc-004)

An inner index that edits only separate scalar places can read the
original storage, including a noncopyable resident. In
`rows[pos][step(edit pos)?]`, the first lookup selects a row before
`step` can change `pos`. If that lookup refuses, `step` does not run.
If the second lookup refuses, the edit to `pos` remains. The same
rule covers a packed read from an array of octets. An exclusive view
allows writes to the storage it borrows, even when the procedure keeps
the view itself unchanged. When a later operand could change the
selected value, a snapshot requires copy permission.

A call can edit one resident per store. For example, `insert(edit store[i].values, edit store[i].edits, item)?` selects two fields of one resident. `pair(edit a[i].left, edit b[j].right)?` selects a field from each of two stores. Arguments evaluate from left to right. The first selection of each store captures its index. A single selection may compute the index. Repeated selections of that store MUST use the same index name or equal integer literals. The ordinary rules for conflicting accesses still apply.

A `place` can select a resident from an exclusive child. In
`place row = right[0]` with `right:mutslice<Row>`, the index is relative
to the child. A call such as `append(edit row.values, &row.count)?`
selects the row once and lends its disjoint mutable and shared fields.
[Child-place example](../../core/tests/integration/source_forms/logical_calls/windows.py)

Selected operands can include windows of the same element. In
`mark(rows[i][..cut], edit rows[i][cut..], step(edit i)?)?`
the read and the edit refer to one row, selected before `step`.
Each written bound is evaluated in argument order. In a logical
call, a scalar value argument preceding an edit observes the earlier
value. A bare scalar place in a positional `invoke` supplies its
value at dispatch, after the bounds have been evaluated. The shared
and edited windows MUST be disjoint. Both exits recover the row
at its captured index. See the [indexed call tests](../../core/tests/integration/source_forms/logical_calls/windows.py).

A path may select several residents, as in `swap(edit books[i].pages[j].image next)?`.
Vive captures the coordinates from the outside in. Arguments sharing
`books[i]` select that book once. Disjoint fields of the book and its
pages may participate in the same call. Each selection must obey the
rules for editing its container. The callee cannot receive overlapping
edits to a parent and its child.

In a logical procedure, a complete frame accepts an expression for
a read-only scalar input or an explicit shared loan such as `&rows[i]`.
A bare numeric literal takes the parameter's scalar type, including
transparent aliases. An integer must fit the parameter's domain.
A decimal rounds at the declared floating-point precision. For a
Boolean input use `true` or `false`. An existing place of either name
keeps its meaning. [Literal inputs](../../core/tests/integration/source_forms/frame_places.py)

For example, `if try vector_swap(edit values,
i, i + 7)` computes the second index before invoking the swap. Expressions
and bounds evaluate in their written order. A bare name supplies its place
at dispatch. If an operand refuses, the enclosing failure handler runs.
Once the call starts, `if try` selects the branch for its exit.
[Computed inputs](../../core/tests/integration/source_forms/logical_calls/arguments.py)

In an ordinary whole-frame call inside a logical procedure, a subscript
with one coordinate selects a resident for an `edit` input. It can name
a field of that resident. For example, `if try insert(store[i].values,
store[i].edits, item, count)` binds the output `count` on success.
A chain of subscripts follows the same selection rules. An optional
`edit` or `move` marker on a frame argument MUST agree with the
receiving formal. `take` also denotes a move in this position.
For example, `if try stamp(edit rows[1,count])` selects a mutable
window. The size check still takes the refusal edge.
The caller supplies all frame positions, including any names supplied
by `..`. This form needs a visible logical signature. An invalid
selection or callee refusal takes the call's refusal edge. Failure
while computing an index uses the caller's current failure handler.
A two-coordinate selection still denotes a window. Indexed edits are
unavailable in parallel, isolated and permission-limited calls.
[Two stores and both exits](../../core/tests/integration/objects/packets.vive)
· [Single-store correspondence](../../core/tests/integration/objects/storage.vive)

After evaluating the arguments, private workers open the residents in order of first selection with [`edit.call`](../../core/spec/SPEC.md#editing-and-forwarding-a-mutable-child). A failed selection restores the earlier residents without calling the callee. Once the callee runs, each resident retains its edits on either ordinary exit. Other inputs may be taken on success if refusal returns them. Fresh outputs are available only on success.

When `rows` is a typed view and `data` is a fixed array of `T`,
`rows[i].data[..]` borrows the array in place. The inferred type is
`view<T>`, or `mutview<T>` with `edit` and a mutable parent.
An array of `u8` also accepts a declared `bytes` or `mutbytes` destination.
Each subscript in the path is evaluated once, from left to right.
Core checks and opens each projection at that point, before evaluating
the next subscript or call argument. A write through the window remains
visible on refusal and fault. A bare `edit rows[i].data` uses the row
snapshot and has no writeback on fault.
[Both forms and their exits](../../core/tests/integration/object_views/access.vive)

A `cell<T>` has a single resident. `&box[0]` lends it and
`visit(edit box[0])?` edits it. An index other than zero refuses.
Both ordinary exits preserve the allocation and any edits already made.
To open a variant arm at an indexed place, pass that place to a helper
as an edit and open the variant there. A chain such as
`edit box[0][i]` can select an occupied slot in a
`cell<slots<T>>`. [Example](../../core/tests/integration/objects/storage.vive)

For a receiver of type `cell<T>` or a shared reference to it, including
through a type alias, `box.field` selects `box[0].field` when `T`
exposes that field. A declared child selection on the receiver takes
precedence. The names `len`, `capacity` and `tag` retain their
descriptor meaning. Select `box[0].len` to name a resident field
`len`. A parameter selecting `box.field` binds the corresponding
resident field. Opening `..box` binds the visible fields of the
resident with the usual wildcard rules. Named parameters, results and
explicit selections take priority in either declaration order.

For an array or buffer payload, a range on the cell selects the same
range on `box[0]` with the caller's shared or edit permission. Both
forms check the range at the same point in evaluation. A single
subscript `box[i]` addresses the cell. A row initializer in a local
`bytes[]` table lends the full shared window of a stored octet
sequence. For a cell containing such a sequence, the row opens
`box[0][..]`. [Checked fields and windows](../../core/tests/integration/source_forms/logical_calls/native_data.py)

A subscript on `slots<T>` selects an occupied index. Borrow its item
or a field with `&jobs[i].body`, or update a field with
`jobs[i].count += 1`. An inner subscript can select a fixed array,
buffer, cell or sparse store. A chain of owning collections such as
`pages[i].items[j].count` lends each resident in turn, even when
its other fields cannot be copied. A vacant or out-of-range index refuses.
In a logical body, `dup`, `case` and the storage `take` and `borrow`
operations can introduce fresh local destinations. Their types come
from the source value, the visible case fields or the element type.
Existing destinations keep their types. The usual permission, loan
and occupancy rules apply on each exit.

A storage place exposes its element count as `.len`. Growable buffers and sparse slots also expose `.capacity` in elements. The receiver's checked type chooses the operation. A type alias such as `type Backing<T> = slots<T>` therefore has both properties. A record with fields named `len` or `capacity` reads its declared fields. After moving `b.left.spare`, the disjoint fields `b.left.len` and `b.left.capacity` remain available. A mutable slice child reports its own window length. The same property expression applies to a borrowed buffer or sparse store and to a store opened from a record. A nested selection such as `drain.entries.cells.len` measures the resident store. An expression such as `&entry.state.key` borrows the original key. Inside `with edit`, a nested path starts at the opened field. Core checks visibility and loan origin for the entire path.

`pack(tree, ..)` and `unpack(tree, ..)` use the record's field names as the local places in declaration order. Explicit operands before and after the range supply their corresponding places. When unpacking a local record or an open record from a direct import, a fresh destination acquires its field’s type. A provider can export an alias of an open record declared earlier in that provider. An existing destination retains its place, including a declared borrow origin.

A named variant payload can share a type within a case. In `variant Offset<T> = Reset | Shift first last:T`, the two `Shift` fields have type `T`. The type never crosses a case boundary. A braced declaration uses `Shift(first last:T)`. Each comma ends a group. A type on its own still names one anonymous field by its position after expansion. For example, `Shift(first last:T, word)` names `first`, `last` and `field2` in order. The fields retain the same types, permissions and positions as when each is annotated separately. [Constructor and match example](../../core/tests/integration/typed_modules/offsets.vive)

A record or variant constructor expression uses the same field order. With `Sample(17, .., 2)`, the explicit operands supply the first and last fields. The compiler looks up each intervening field by name in the current scope. In `Sample(17, ..row, 2)`, those field names come from the receiving `Sample` and their values come from `row`. Write a scalar literal after the dots, as in `Sample(17, ..0, 2)`, to supply that literal to each intervening field. A constructor takes at most one range. The expanded operands keep their ordinary types, evaluation order and copy requirements. Write `move` explicitly for a field that transfers ownership. A literal range cannot repeat a call or other computation.

Write `.(first, .., last)` when the destination determines the record type.
For example, `fn bounds(low high:word) -> span:Span = .(..)` fills a `Span`
from its field names. A declared field or a concrete procedure input can
also supply the type of a nested constructor. Use the record name when
introducing a local whose type comes from its initializer.

Use a bare case name when the expected type supplies the variant.
A qualified case such as `Offset.Shift(first, last)` also names the
family and can introduce a local with `:=`. The family uses the same
visible type names and aliases as an annotation. A matching destination
supplies any required borrow origin. When the qualifier names the
destination's alias, the written type arguments also supply parameters
that the alias body omits. Callable names and
record constructors keep their ordinary precedence. A qualifier grants
no access to private or sealed constructors. `Offset::Shift` reads
the case's ordinal. Explicit type arguments follow the case name, as
in `Offset.Reset<u16>()`.

Named records and qualified cases can infer their type arguments. With
`struct Pair<T> left right:T` and `n:u16`, `p := Pair(7, n)` creates
a `Pair<u16>`. The constructor uses explicit type arguments when
present. Otherwise a declared destination can determine the type,
including through a transparent alias. Without that context, Vive
expands field names, ranges and defaults, then matches declared places
to their field types by the same structural rule as a generic call.
For each remaining parameter, computed fields supply their ordinary
types. A `.(...)` or `.(...)?` field uses the resulting type.
Numeric literals and bracket lists of literals take that type or
supply their ordinary types if the parameter is still unknown. `Pair(7, 8)`
infers `Pair<word>`, and `Pair(7, u16(8))` infers `Pair<u16>`.
Bindings at each step must agree. If a parameter is absent
from all fields or the types conflict, supply the full type list or
declare the destination type. Inference evaluates no field and leaves
transfers and refusals unchanged.
[Examples and refusals](../../core/tests/integration/source_forms/logical_calls/constructors.py)

For a destination of type `T[n]`, `[v0, v1, ...]` and `.(v0, v1, ...)`
take exactly `n` positional expressions, in increasing index order. A
nested field, parameter, result or concrete alias can supply the
element type and length. Without an expected type, a nonempty bracket
list infers its length from the number of elements. Declared places
supply a common element type. Without a declared place, computed
elements supply that type to numeric literals and `.(...)`, as for
generic fields. With `struct Cell value:word`, `[Cell(3), .(7)]` has
type `Cell[2]`. With `n:u16`, `row := [7 n]` creates
a `u16[2]`. Both `[row, [1 2]]` and `[[7 n], [1 2]]` have type
`u16[2][2]`. A list of literals still needs the exact element count
at each depth. Specify an array type to resolve conflicting types.
In brackets, a comma may follow each expression.
An operator continues the preceding expression, so write
`[x, -y]` for two elements. Shared byte rows form a local `bytes[]`
descriptor table, with or without a declared type.
Each array operand uses the ordinary field conversion, copy or explicit
move. `[v0, v1, ...]?` and `.(...)?` check integer conversions. The constructor packs its result
after all operands succeed. Refusal skips later operands and preserves
earlier edits. Use `..0` as the initializer of the whole array to fill
it with typed zeros.

Append `?` to a record or variant constructor to check integer conversions.
For example, `Sample(..)?` and `.(..)?` initialize records. Given
`variant Token = End | Letter byte:u8` and a destination of type `Token`,
`Letter(n)?` converts `n` to `u8`.
Each integer field receives the value of its initializer after evaluation.
For example, if `base` has type `i8`, `base +% 1` wraps in eight bits before
conversion to the field's type. A literal expression takes its type from
the field. A conditional supplies its selected arm. An out-of-range
result takes the enclosing refusal edge before the next initializer
runs. The constructor drops fresh owners from earlier initializers on
refusal and transfers explicitly moved local places when it packs the
record or injects the variant arm. Ordinary callable resolution still takes priority.
[Executable examples](../../core/tests/integration/source_forms/logical_calls/constructors.py)

With a known destination type, `..0` can also initialize the whole
place. The fill descends into fixed arrays and visible
records whose fields can each be initialized this way.
An integer initialized to zero must admit that value.
Booleans receive `false` and floats receive positive zero. An array
copies one initialized element if its type allows both copying and
forgetting. Otherwise it initializes each element independently in
index order. A refused initializer drops the completed elements.
A helper taking `edit rows[i]` can modify a selected owner within the
fixed array. An invalid index refuses before the helper runs. On
either return edge the array retains the element with all edits the
helper made. For a `buffer<T>` or `slots<T>`, the
initializer creates a fresh empty store with the ordinary checked
zero-capacity operation. It needs no value of `T`.

On a variant, `derive zero` makes a typed `..0` initialize the first
case. Each field of that case must admit its own typed empty value.
The initializer selects the case
directly, even when a callable has the same name. Importing the
initializer does not grant access to a private representation.

A private product can declare `derive zero` for a fresh empty value,
including when it has a disposer. In `derive zero(mask: word.max)` the
mask starts at the largest word. Overrides use integer literals or
integer type constants, must fit their field types and follow field order.
All other fields use their own typed fill. A typed `..0` uses that empty
value even through an alias or import. A peer named in `open in` can
use it without access to the types of private child fields. The ordinary
constructor keeps its field defaults. Writing `T(..0)` explicitly fills each field and
requires access to the constructor. A custom allocator, scoped borrow,
alternative or other owner without a fill requires explicit construction.
If any subsequent operand refuses, the constructor drops its unnamed
owners in reverse order. Named moves take effect at the final pack. [Worked example](../SYNTAX.md#construct-records-from-named-inputs)

`with edit record` opens typed record fields as places. A direct import supplies the fields of public records and variants. Private records and resources can be opened in their defining module. A previously declared local type alias supplies the underlying fields with its type arguments substituted. Normal completion and refusal reassemble the record from its current fields.

An optional `as` pattern binds the fields in declaration order. In `with edit tree as ..`, the block uses the declared field names. A name before or after `..` binds that position explicitly. For example, `as resident ..` gives the first field the local name `resident` and uses the declared names for the rest. The same pattern applies to `with move`.

`set row(total: count, step)` assigns the selected members of a writable
record place. Each item names a distinct field and optionally supplies an
expression after `:`. A bare field uses the corresponding name from the
caller's scope. The receiver can include member selections and subscripts.
Evaluate its indices once in source order before the first right side. Then
evaluate each value and publish it using the ordinary typed assignment for
that field. A later value can read an earlier write. On refusal, the caller
sees all writes that reached publication.

Append `?` to use the checked integer conversions of record construction
for each field. Given `value:u8` and `next last:u16`,
`set row(value: x, next: row.value +% 1, last)?` first checks and writes
`x`. The second initializer reads the new byte, adds one in its own width
and widens the result. If `last` falls outside its field's range, both earlier
writes remain visible and `row.last` keeps its previous value.
[Indexed update example](../../core/tests/integration/source_forms/logical_calls/constructors.py)

A path such as `with edit frame.body as Data(items)?` opens each enclosing
record in turn. At a variant, the pattern selects an arm and names its
payloads in declaration order. Separate names with commas, use `..` to
bind intervening fields by name, and write `()` for an empty arm. A miss
propagates refusal with the variant intact. On a hit, `edit` restores
the selected arm from its current payloads on both ordinary exits.
`move` restores it on refusal and consumes it on success. Enclosing
records close from innermost to outermost and require live fields.
The usual visibility rules apply to both taking an arm apart and
putting it back. [Example](../SYNTAX.md#edit-an-arm-of-a-nested-variant)

A block can direct propagated failures to a shared local handler with `on fail goto label`. The handler observes the current values and previously published writes. An inner scope unwinds records opened after the handler was installed. An explicit refusal edge still chooses its own label. `with move` opens the same fields for a consuming operation and reconstructs the original record on refusal. Core verifies each field’s liveness, type and borrow authority.

`retry` defines a block whose operations can resume at its entry on refusal with `or retry`.

A move can name an opened field by its path or its local binding. After
opening both `row` and `row.box`, `move row.box.data` transfers the
opened slot. A constructor takes that slot after evaluating its other
operands, so a refusal can still restore the original product. Moving
a field of an unopened record requires it to be the sole field.
[Nested example](../../core/tests/integration/source_forms/opened_moves.vive)

### Scoped disposal

In a logical `fn`, `using name := expression` binds a local and
registers its disposal after initialization succeeds. Use
`using name:Type := expression` or `using name:Type = expression`
to supply the local's type. `using name = expression` assigns to a
place before registering it. `using name` registers an initialized
place. An indented body gives any of these forms its own scope.
Without a body, the enclosing block sets the lifetime.
On leaving the scope, Vive runs the registered drops in reverse order.
A return evaluates its results first.
An explicit `fail` also closes active scopes. `break`, `continue` and
`or retry` close only the scopes the transfer leaves.

```vive
fn pair(page:word) -> found:word
  using first := claim(page)?
  on fail return first.page
  using second := claim(page)?
  return second.page
```

Here [`claim`](../../core/tests/integration/allocators/pins.vive)
acquires a pin. If the second call refuses, the handler can still read
`first`. If both succeed, `second` is dropped before `first`.
A propagated refusal runs only the drops and record restorations
registered since the selected handler. An abrupt fault uses the
[Core fault rules](../../core/spec/SPEC.md#disposal-and-fault-cleanup).

Core checks each generated `drop`. Keep the place live and disposable
at that point, and end any conflicting loans. Use a refusal handler
instead when success moves the owner elsewhere. An explicit jump to
a named label uses its written edge and must satisfy the destination's
ownership obligations.

`using on fail` accepts the same bindings, assignments and initialized
places as `using`. It installs `on fail drop(name)` after successful
initialization. An indented body sets the handler’s scope. The ordinary
refusal handler rules apply. On success the caller still owns the
place and can transfer it.

### Transfer a fresh owner

Pass a constructor or single-result call directly to a `take` parameter
when the caller has no use for a returned owner.

```vive
fn vector_push_slice<T>(edit rows:Vector<Vector<T>>, src:slice<T>)
  vector_push(edit rows, vector_from_slice(src)?)?
```

In this [library function](../../core/std/owned_vector.vive), the new row
belongs to the caller until the push starts. If evaluating a later
operand or selecting an indexed resident fails, the caller disposes of
the fresh owners it already holds, in reverse order. Once the call
starts, its refusal signature determines which of those owners come
back. The caller drops those before invoking its failure handler. Core
checks the required disposals. To recover an item on refusal, bind it
to a local and pass `move item`.

### Release owners on refusal

A direct call can inherit the absence of refusal through local helpers
that use `?`, including calls to a dependency whose checked interface
excludes refusal. The checker can then admit a live output across the
call. This requires a fixed implementation and a complete set of operands.
A checked window can still refuse before entry. See the
[Core rule](../../core/spec/SPEC.md#vc-003) and [example](../../core/tests/integration/source_forms/propagate.vive).

<a id="framed-refusal-cleanup"></a>
In a logical procedure, `on fail` installs a handler for subsequent
propagated refusals in the current lexical scope. Its body can be a
statement or an indented block. Install each handler after acquiring the
owner it releases.

```vive
fn sum(mode:word) -> result:word
  on fail return 99
  let first second:owner
  owner.from first 7 ?
  on fail drop(first)
  owner.from second 5 ?
  on fail
    drop second
  guard mode == 4
  result = first[0] +% second[0]
  drop first, second
```

If the second allocation refuses, the first owner is dropped and the
outer handler returns 99. If the guard refuses, cleanup releases the
second owner, then the first. Each handler runs with the preceding
handler active. Falling through its body or propagating a refusal from
it continues to that preceding handler, or to the procedure's refusal
exit when the chain ends. An explicit `fail` skips the handler chain
and exits the procedure, running the [scoped drops](#scoped-disposal).
Use a `guard` when a failed condition should run the handlers.
The success path above releases both owners and returns
12. Core checks the live places along each of these edges.
[Allocation and cleanup fixture](../../core/tests/integration/source_forms/propagate.vive)

In a logical body `drop(x, y)` and `drop x, y` perform the same ordered disposals. The same rule applies to `clear`. A parenthesized call to a declared procedure of that name retains its usual call meaning.

### Share named integer codes

A short enumeration can share its header row. For example, `codes Phase = Idle Wait=7 Resume` assigns the values 0, 7 and 8. Spaces on either side of the member’s `=` are optional, so `Wait = 7` has the same value. When a member follows the standalone `=` on the header row, the enumeration ends on that row. If `=` ends the header row, indent the members on subsequent lines. The next declaration at the left margin ends the family. In either form, `import Blue as Sky` in the list declares four members. These forms admit and export the same family as the corresponding block with `end`.

<a id="s-frame-003"></a>
**S-FRAME-003 - Named integer codes.** A `codes` declaration assigns a word to each member. By default the values start at zero and increase by one. The following logical procedure returns 2.

```text
codes Color c VIVE_CODES_COLOR
  Red Green
  Blue
end

fn blue() -> tag:word = Color::Blue
```

In the block form, the header and the closing `end` each occupy a line at the left margin. Give one or more names on each member line. Indentation is optional. Even at the left margin, `pub signature Blue` declares three names. At file scope, template keywords are also literal member names. Use `static codes` to generate members. Blank lines and `#` comments contribute no names. Family and member names use ASCII letters or underscore initially and ASCII letters, digits or underscore afterward. Members must be distinct within their family. Family names and requested C macro names must be distinct across the linked declarations.

Use `Color::Blue` in an indented procedure, a grouped match arm or a family argument. The two colons select the integer value. A single dot in `row.Blue` selects a field. The stored value uses the enclosing field’s declared representation. Appending members preserves the earlier values. Reordering can change implicit values seen by callers and stored records.

At the left margin, `codes: Color, Status` selects code families for
later logical procedure bodies in the same file, including inline
expressions. A later directive replaces the list. An indented
procedure can select its own list on the first body line. Align the
next statement with that line. This list replaces the file selection
for that procedure only. Each family must be visible to the procedure
and named once. A space or comma separates successive selections, as in
`codes: Color::* Status`. Importing the file leaves the caller’s selection unchanged.

With one family, `::Blue`, `::[Red, Blue]` and `::*` use that family.
With several, a relative name must belong to exactly one selected
family after static row substitution. Even equal values with the
same name are ambiguous. Give sets, wildcards and ambiguous names an
explicit qualifier, such as `Color::[Red, Blue]`. Keep the qualifier
adjacent to the first colon. Declarations and arguments to `expand`
are read before the body, so use qualified names there.

To import the member names of a family for logical value expressions,
write `codes: Color::*, Status`. This selection lets `tag == Red`
compare `tag` with `Color::Red`. The suffix `::*` is adjacent to its
family name. Each scope selects which families to open. The same
lookup applies to each literal alternative in a match arm such as
`Red | Blue | 9`. An explicit `as Color` selects that family first.
A place binding
such as `let Red:word = x` supplies the value of `Red` from that
declaration onward. A bare import that also names physical storage in
the finished procedure requires qualification, including a read
reached by jumping back from a later assignment. A bare member used from several opened families
is ambiguous even when their values coincide. Qualify it with its
family name. `::Red` uses the full selection, including `Status`.
A single `*` opens every subsequent family in a file or procedure
selection. `codes: * Color Status` opens both families. In
`codes: Fault * Color Status`, all three contribute relative `::`
members and `Color` and `Status` also contribute bare names.
At least one family must follow the marker.
Field and call names, argument labels and reflection keys keep their
ordinary lookup. Use marked codes in type dimensions and physical frame
operands. Each imported value expands to its integer literal. A logical
set test such as `tag in [Red, Status::Ready, 42]` resolves each bare
member in the current scope. Set members must be constants. If `Red`
names a place, use `Color::Red` to select the code. In a qualified set
such as `Color::[Red, Blue]` every member belongs to `Color`.

On one row, a complete list of plain names and unsigned integer
literals can use spaces between its members, as in `tag in [Red Blue 7]`.
The same spelling applies to the member names in `Color::[Red Blue]`.
Use commas throughout a list containing an individually qualified
member. Each space-separated list expands to its comma-delimited form.

See the [procedure](../SYNTAX.md#choose-a-code-family-for-one-procedure)
and [file](../SYNTAX.md#share-code-names-across-procedures) examples.

In a word match, `match tag as Color` resolves bare arm labels such
as `Red | Blue` in that family. An unknown member is an error. Numeric
literals, qualified codes and the final `_` retain their meaning. The
subject and arm bodies use their enclosing scopes. Each nested match
chooses its own scope. The subject can still hold any word.

`maskof(Color, Red, Blue)` is a word literal with the bits at those
assigned code values set. With just the family name, `maskof(Color)`
includes every member. In `maskof(Color, Red, Blue: enabled)`, the
`Red` bit is set unconditionally. The `Blue` bit is set if `enabled`
is nonzero. Member names resolve in the selected family. The expression
after each colon uses the ordinary value scope.

In a logical body, a code member's `.mask` projection is its one-bit word mask.
For example,
`Color::Blue.mask` is `maskof(Color, Blue)`. An active code selection also
allows `::Blue.mask`. The code is checked against the same 64-bit bound
before expansion. `Color::Blue` still denotes the assigned code, including
when it indexes a column named `mask` as in `Color_mask[Color::Blue]`.

A repeated member sets one bit if any occurrence includes it. Each
condition runs once in source order, even when an earlier occurrence
set the bit. Refusal stops evaluation at that condition and follows
the usual refusal continuation. Each selected code must be below 64,
even with a false condition or wrapping arithmetic. In a logical body, a declared callable
or constructor named `maskof` takes precedence.

In an indented logical procedure, `Family.len` gives the number of members of a visible code family as a word literal. It counts every member, including those of a projected family, regardless of assigned values. A value named `Family` takes precedence.

The [computed table directive](../../core/spec/SPEC.md#computed-tables) accepts a decimal count or `Family.len`. In this directive the family name is resolved at compile time. `tabulate Family.len` evaluates the procedure for consecutive indices starting at zero. It takes the table element type from the fresh result. Outside that interval the ordinary body determines the outcome. [Inline C and C++ callers](../../core/design/packages.md#tabulate-an-indexed-value) can share the compiled table.

In an indented logical procedure, `nameof(Family, tag)` evaluates the word expression `tag` once. It borrows the exact member spelling as immutable `bytes` from the visible family. A value with no member takes the ordinary refusal path. The spelling is independent of any `bytes` column used for lookup. A declared callable or constructor named `nameof` takes precedence.

A visible variant also supplies a code family. For `variant Answer = Empty | Data value:word`,
`Answer::Empty` is 0, `Answer::Data` is 1 and `Answer.len` is 2. Read
`answer.tag` for the active ordinal. This preserves the value and any
payload, even through a shared reference or an indexed field. The
read has the visibility rules of matching. A product field called
`tag` remains an ordinary field. Ordinals follow declaration order,
so changing that order can change stored codes. An explicit `codes`
family of the same name takes precedence for named constants.

Use `static for member in Answer` or `static for (member, value) in Answer`
to generate code for each alternative. For a code family without columns,
the pair binds the assigned value, including any gaps.

A fixed array count can combine integer literals, visible member values and
family lengths with `+`, `-`, `*`, `/`, `%` and parentheses. The calculation
uses exact integers with ordinary precedence. Division truncates toward
zero. Divisors must be nonzero and the final length must be positive.
A single count accepts the same integer spellings as an expression.
For example, `u8[0x10]` and `array<u8,1_6>` each hold 16 octets.
For example, `array<u32,Color.len*Answer.len>` has six elements and
`array<u32,Color::Blue>` has two. Keep the expression together in a
single-line record declaration. In a type, `Color.len` always denotes the
family size. `Color::count` requires a member named `count`.

Write `Name=value` or `Name = value` on one line to specify a wire value. Use a decimal or hexadecimal unsigned word or a nonnegative integer-valued property of a built-in scalar. For example, [`Last=word.max`](../../python/examples/cpython/lib.vive) assigns the largest word. An explicit value can be smaller than the preceding one. Each bare name takes the next value. All values in a family must be distinct and fit in 64 bits, including the successor of an explicit value. `tag in Family::*` tests membership in the full set. `tag in Family::[First, Last]` means `tag in [Family::First, Family::Last]`. Every listed name must belong to the visible family. Names may repeat. `tag in Family::[]` requires a visible family and always returns false after evaluating the subject. A compact half-open range requires a representable upper endpoint. Sparse values and the largest word can be tested by listing the individual values.

```text
codes Event c VIVE_CODES_EVENT
  Start=0x20 Pause Resume
  Stop=0xff
end

fn known tag:word -> yes:word = tag in Event::*
fn boundary tag:word -> yes:word = tag in Event::[Start, Stop]
```

`known` accepts 32, 33, 34 and 255. `boundary` accepts only 32 and 255. `VIVE_CODES_EVENT(ITEM)` supplies these values in declaration order. If a wire value is sparse, use it as a key in a map or switch. The linked [family resolver](../../proofs/lean/ViveProofs/Imports/Visibility.lean) sees declarations from its own file and its import closure under a catalog with unique family origins. [Admission and assignment](../../proofs/lean/ViveProofs/Codes/Header.lean) · [Membership](../../proofs/lean/ViveProofs/Codes/Membership.lean) · [Archive round trip](../../proofs/lean/ViveProofs/Codes/Archive.lean)

A static row inside a logical procedure supplies whole names and parts of names. With `name` bound to `Red`, `Color::name` selects `Color::Red` and `shade_{name}(x)` calls `shade_Red(x)`. Nested rows can use qualified names from an outer row. [Static calls](../../core/design/packages.md#share-integer-codes-with-a-c-or-c-caller)

A `static table` names literal rows for reuse in `static for`, `static expand` and `static codes`. Each indented line supplies one or more rows separated by commas. A row consists of space-separated cells or a parenthesized tuple. The first row establishes the width, and each selector binds that many fields. Use `_` for a field you want to skip. The compiler keeps repeated rows in source order and resolves symbols in the generated declarations or statements.

```vive
static table Contributions
  base 2
  extra 3, base 1

fn score base extra:word -> result:word
  result = 0
  static for value factor in Contributions
    result +%= value *% factor
```

Here `base` and `extra` name the inputs of `score`. A second procedure can select the same rows with its own `base` and `extra`. An earlier declaration, a direct or transitive import, or an archived package header can supply a table. Its rows live in source metadata. To publish numeric codes or a spelling lookup, project the selected rows into a `static codes` declaration. [Imported example](../../core/tests/integration/packages/interop_templates.py)

In named tables and literal lists, a cell can be a single `infix-op`. Separate it from neighboring cells. For example, `+% 1` supplies two cells and `+%1` is invalid. For a written expression such as `10 {op} 2 * 3`, braces identify the operator before substitution. The substituted operator has its usual expression precedence. A numeric operator also works in a local update. When `combine` is `*%`, `total combine= x + y` means `total *%= x + y`. A written comma after `total` introduces another destination and cannot precede the operator.

Append `=` to a static table header to generate its rows with the
selectors and fragments available to `static codes`. Each emitted line
has the ordinary table row syntax. For example, the following table
produces `(read_base, 2)`, `(read_extra, 3)` and `(read_base, 1)`
in order. A consumer resolves each reader name in its own scope.

```vive
static table Readers =
  static for field scale in Contributions
    (read_{field}, scale)
```

A generated table can select earlier collections in its own file and
collections from its imports. When a declaration selects generated rows
from another source file, the provider must precede the consumer in the
dependency order. Packages retain the resulting literal rows.

A static list in a procedure or a `static codes` declaration can continue on later lines inside its brackets. Row expansion finishes before call parsing, so each interpolated procedure name sees the row that supplied it. [Multiline example](../../core/tests/integration/source_forms/logical_calls/native_templates.py)

Inside a logical procedure, `static for name in Color` binds one name at a time from a visible code family. Expansion follows declaration order, including when the assigned integers are sparse or decrease. For the first row of `Color` above, `Color::name` and `Color::{name}` both select `Color::Red`. The call `shade_{name}(sample)` selects `shade_Red(sample)`. A literal list can select a subset.

A top-level loop accepts single names and tuples. It can select an earlier family from the same file, an imported literal family or a resolved family in a package header. If a direct or transitive import has no path back to the consumer, its generated code families and tables are also visible, including names computed by templates. Its generated nominal types participate in short-name selection. Within an import cycle, generated names from another file become available to procedure bodies after declaration expansion. Each row generates declarations, and the incoming arithmetic mode resumes after the loop. [Static code iteration](../../core/design/packages.md#share-integer-codes-with-a-c-or-c-caller)

For a code family with columns, `static for (member, event, cost, text) in Action` binds the member first, then all three attributes of the same row in schema order. The tuple needs one distinct parameter per field, including the member. Unsigned fields yield word literals, floating fields yield their IEEE bit words, and byte fields yield quoted byte literals. `static for member in Action` selects only the member. Imported package headers provide the same rows to expansion. [Column example](../../core/design/packages.md#attach-attributes-to-named-codes) · [Row reader](../../proofs/lean/ViveProofs/Parser/Family/Table.lean)

Inside a named tuple loop, calls accept both whitespace operands and parenthesized operands. For example, `invoke pair total value tmp ?` passes the current row’s `value` to `pair`. A bracketed table starts with `in [` after the binder.

Write `codes Color c` to request the conventional C macro. Insert an
underscore before an uppercase letter after a lowercase letter or
digit, and between two uppercase letters when the second begins a
lowercase word. Keep existing underscores, capitalize the name and
prefix it with `VIVE_CODES_`. For example, `HTTP2Code` becomes
`VIVE_CODES_HTTP2_CODE`. A symbol that collides or fails the ordinary
macro checks needs an explicit name.

The optional `c VIVE_CODES_COLOR` emits an X-macro in the package’s C header. Its name must begin with `VIVE_CODES_`, contain a suffix and exclude consecutive underscores. For this family, `VIVE_CODES_COLOR(ITEM)` expands to `ITEM(Red, 0) ITEM(Green, 1) ITEM(Blue, 2)`. The generated macro and the Vive expressions use the same order. The family is available through file imports and archived package dependencies. [C and C++ example](../../core/design/packages.md#share-integer-codes-with-a-c-or-c-caller) · [Archive client](../../core/tests/integration/packages/interop_codes.py)

An optional trailing `lookup read_color` declares `fn read_color name:bytes -> tag:word` in the current namespace. It returns the assigned value of a complete, case-sensitive name. An empty input, a partial name, an embedded zero byte or another unknown spelling refuses with the result vacant. A requested lookup compares literal words for small vocabularies. When the compiler can reduce dependent probes within the current storage budget, it selects one candidate using a directory and packed rows, then compares the complete name against a byte table. The sorted bucket search uses four tables. Each private table fits the 65,536-element limit. [Lookup strategy](../../core/Vive/Surface/Frame/Family/Lookup.lean) · [Single-candidate placement](../../core/Vive/Surface/Frame/Family/Lookup/Single.lean) · [Search bodies](../../core/std/code_lookup.vive)

### Attach columns to a code family

Under `columns`, each data row gives a name and one value per varying attribute. The row’s tag is its zero-based position. Put a sparse wire identifier in a numeric column. For example, with the `Event` declaration above, `Action::Begin` is 0 and `Action.event[Action::Begin]` is 32.

```text
codes Action c VIVE_CODES_ACTION lookup action
  columns event:u8<Event> cost:u16 label:bytes
  Begin Start 40 "begin stream"
  End   Stop  12 "end stream"
end

fn event_for name:bytes -> code:word
  row = action(name)?
  return Action.event[row]
```

A named member supplies its index to a declared column of its own family.
`Action::Begin.cost` reads `Action.cost[Action::Begin]` and yields 40.
The same rule applies to floating-point and byte columns. Relative
`::Begin.cost` selects its family under `codes:`, and `Begin.cost`
works for an opened member. Resolve the member by name before selecting
the column. A local binding takes precedence over an opened member name.
Once the member resolves, its column belongs to that family even if a
local place or a different family has the same generated table name.
If the member name is ambiguous, qualify it with its family. The
`Family::Member.mask` form denotes the member's bit mask. Use `Family.mask[index]`
for a column called `mask`.

An attributed row can start with a nonempty parenthesized group of names.
`(Begin Resume) Start 40` expands to `Begin Start 40` followed by
`Resume Start 40`. Each name receives its own row number in the written
order. Lookup, static iteration and the C macro use the expanded rows.
In a braced `codes` directive, write `(Begin Resume)(Start, 40);`.
Member names are distinct within their family. A selected lookup column
requires a distinct key for each expanded row.

In a `static codes` declaration, indent fields beneath a bare `columns` to
group a wide schema across lines. The fields follow source order. Dedenting
to the `columns` margin starts the entries or an `order by name` directive.

Column names are distinct identifiers. An unsigned column may name a visible code family after its width, as in `event:u8<Event>`. Every cell in that column must be a bare member of `Event`. The usual import rules apply. Without a family annotation, a cell accepts a word literal, a qualified member such as `Event::Start`, or an integer-valued property of a built-in scalar type. For example, the [little-endian cell layouts](../../core/std/byte_layouts.vive) use `u16.max` for a 16-bit mask. Scalar properties also work in unsigned column defaults and in numeric tables with a column schema. The value must be nonnegative and fit the declared `u8`, `u16`, `u32` or `u64` width. `word` denotes `u64` in code and numeric table columns, including `word<Event>` and `word<Event.mask>`.

With `event:u8<Event> = ..`, each omitted cell selects the member of
`Event` with the same name as its row. A grouped row `(Start Resume)`
selects `Event::Start` and `Event::Resume` separately. Both must exist
and fit the column width. An explicit cell overrides this default.

Use `flags:u16<Event.mask>=0` to select one bit by member name. A `Start` cell stores `1 << Event::Start`, so an ordinal of zero sets the lowest bit. A `0` cell stores the empty mask. The family must be visible and the selected bit must fit the declared width.

Give a column a default with `event:u8<Event> = Start` or `cost:u16=40`. A positional row supplies columns in declaration order. After the last required column, it may stop or give remaining overrides in declaration order as `name: value`. A row with fewer cells than the position of the last required column supplies each required cell in order. In a row with named overrides, place each `name: value` at the defaulted column’s position among the required cells. For `columns event:u8<Event> = Start cost:u16 label:bytes = ""`, the row `Begin 40` takes the default event and label, and `Begin 40 label: "ready"` overrides the label. The rows `End Stop 12`, `End event: Stop 12` and `End Stop 12 ""` all supply the same three values. `End Stop 12 label: "done"` names the final override. A row may name a defaulted column once. The compiler restores the full row before checking types, resolving names or selecting a lookup key. In braced declarations, leave a space between `>` and `=`.

An indented `static codes` declaration takes the same header options and an optional column schema. It expands literal rows, statement fragments and nested `static for` loops in order. An indented block after `expand` supplies the fragment’s `..body`. On each visit, the enclosing selector binds its names in both the arguments and the supplied rows. The fragment splices those rows at the marker, including inside a bracketed literal list. Its own selectors then expand in order. Grouped names, sorting and lookup use the resulting members. The same sequence applies to `static table Name =`. [Text rows](../../core/design/packages.md#derive-a-lookup-from-several-code-families)

A loop can bind members or tuples from the same families as a top-level declaration loop, or from an explicit list on its header line. Without columns, each expanded row uses ordinary code numbering. For example, `member=value` inside `static for member value in Color` copies each name and its assigned integer, including gaps. Use braces to combine a binding with part of a name, as in `Hue{kind}::{member}`. Tuple bindings use the same attribute representations as procedure loops. Families used to evaluate a tuple must already be visible in the file. Numeric references in emitted cells follow ordinary import rules.

Use `static let`, `static if` and `static else` among projected rows
with the same constant expressions as a procedure. A binding is in
scope for the following rows of its block. An `else` belongs to the
preceding `if` at the same indentation. Only the selected body emits
rows or evaluates nested directives. The resulting members determine
the ordinals, lookup and C header. A changed input can cause a previously
excluded member to enter the catalog. These rules also apply when the
input comes from a compiled package. [Derived catalog](../SYNTAX.md#derive-a-catalog)

In a projected row, `(alias_{member} member)` names two entries with the same cells. The compiler substitutes the loop bindings and expands each group before sorting. Place `order by name` before the first member row, after any schema, to sort the expanded rows lexically by member name before the compiler assigns values. Duplicate names are errors. Name lookup, lookup by a byte column, static iteration and the C header all use this final order. [Combining code families](../../core/design/packages.md#derive-a-lookup-from-several-code-families)

A parenthesized byte cell joins its pieces after static substitution. A quoted
piece supplies its literal bytes, and `..` supplies the exact member name. For example, the row
`(input output) ("missing " .. " field")` supplies `"missing input field"` and
`"missing output field"` in a column declared `message:bytes`. A loop may
supply a quoted piece such as `reason` in `("transfer " reason " failed")`.
Each piece has the ordinary byte-literal escaping rules, so a `\x` escape
takes both digits from its own quoted literal.

In a `static codes` row, write `..Family.field` inside the parentheses
to insert all the byte values in that column. The source family must
be visible to a static loop at this declaration, and `field` must have
type `bytes`. The compiler joins the decoded cells in their final row
order, including any `order by name` applied in the source family.
Include separators in the contributing cells. To insert one cell, use
`Family::Member.field`. The member is selected by its assigned row
number and the field must have type `bytes`. Both pieces can use loop
bindings, as in `(Kind::tag.annotation ..Arg{kind}.label)`. The resulting cell is a literal for
indexing, lookup and export. [Example](../SYNTAX.md#share-column-types-across-tables) · [Splice order](../../proofs/lean/ViveProofs/Parser/Family/Projection/Splice.lean)

Write `Family.column[row]` in a logical procedure to read an attribute by index.
A local place named `Family` takes precedence. Otherwise the family follows
the same visibility and short-name rules as a qualified member. The index
is evaluated once. An out-of-range read refuses.

Each unsigned column generates a `Family_column` table in source row order. The procedure `event_for` returns 255 on `"End"` and refuses on an unknown name. A `bytes` column takes a [physical byte literal](#s-lex-001), including embedded zero and hexadecimal escapes. Indexing borrows the selected literal as immutable `bytes`. The result accepts the usual byte selectors and windows directly, as in `Action.label[row].len`, `Action::End.label[0]` or `Action.label[row][1..]`. The row is selected before the next coordinate is evaluated. The spelling `Family_column[row]` also works. For that spelling, a place or numeric table of the same name takes precedence over a byte column. If two byte columns have that name, use the dotted form to select the family. The exported header records the exact bytes. A C macro row carries the member name, dense index and all attributes in schema order. A byte attribute supplies a C string literal there. [C++ example](../../core/design/packages.md#attach-attributes-to-named-codes)

Write `codes Action c VIVE_CODES_ACTION lookup action by label` to select the `label:bytes` column as the lookup key. With this header, `event_for` returns 255 on `"end stream"`. Each key must be nonempty and distinct after decoding the literal. UTF-8 text and escapes contribute their exact bytes, including zero and values outside UTF-8. Lookup compares the complete sequence and returns the row number. A miss refuses with the output vacant. Other byte columns can contain empty or repeated labels. [All-input lookup theorem](../../proofs/lean/ViveProofs/Codes/Lookup.lean) · [Column keys](../../proofs/lean/ViveProofs/Codes/Lookup/Labels.lean)

A left-margin `columns: mode:u8<Mode> count:u16` supplies types for
subsequent code tables in this file. For example, `columns count mode=Slow`
keeps that order, takes `count` from the row and uses `Mode::Slow`
for every member. A type written on a table column overrides its
default. Adjacent names can share the next written type in a code or
numeric table and in the module declaration itself. A bare name in a
table uses its lexical type first. For example, if `count` has type
`u16` above, `columns count low high:u32` keeps `count` at `u16`
and gives `low` and `high` type `u32`. An unresolved name still
requires a type. A new
`columns:` replaces the selection, and an empty one clears it.
Imports and archives expose the resolved schema.

A floating column uses `f32` or `f64`. Each cell in a code family or
numeric table accepts a decimal such as `16`, `-0.0` or `1e3`, or
an integer ratio such as `1/3` or `-22/7`. Write the numerator and
denominator in decimal with no spaces around the slash. Both allow
digit separators. Only the numerator can take a minus sign, and the
denominator must be positive.

The compiler rounds the exact value once to the column's precision,
to nearest with ties to even. For example, `-0/7` gives negative zero.
A Surface index expression returns the float. A Core table read sees
its bits in a `u32` or `u64` word. C99 and C++17 macros expose the
same numeric constant, including signed zero and signed infinity.
[Column cells](../../proofs/lean/ViveProofs/CodeColumns/Cells.lean) · [Floating tables](../../proofs/lean/ViveProofs/CodeColumns/Projection.lean)

The [column elaboration theorem](../../proofs/lean/ViveProofs/CodeColumns/Document.lean) characterizes successful reading of a schema and every cell. The [projection lemmas](../../proofs/lean/ViveProofs/CodeColumns/Projection.lean) identify each numeric table entry and byte payload in the emitted declarations. Re-reading the [normalized attribute header](../../proofs/lean/ViveProofs/CodeColumns/Archive.lean) restores the original name index. The [header reader](../../proofs/lean/ViveProofs/Codes/CHeader.lean) checks the actual emitted X-macro against the original declaration. It proves callback order, tag and argument spelling. For a numeric float, the parsed hexadecimal coefficient and signed exponent denote the exact source value and recover its bits. For a byte label, printable characters and three-digit octal escapes recover the exact input bytes. A certificate for both the lookup and header equates a search hit with the corresponding macro row. The host supplies preprocessing, math-header constants and C evaluation.

For a signed decimal in a floating column, the [rounding proof](../../proofs/lean/ViveProofs/Arithmetic/Floating/Decimal/Columns.lean) starts at the literal’s digits and exponent. It identifies the single binary32 or binary64 result of rounding the exact decimal ratio to nearest, ties to even, and connects those bits to the value written in the C header.

### Expand declarations at compile time

A top-level `fragment Name(parameters)` defines a reusable sequence of source lines. An indented `expand Name(arguments)` inserts them at the call site before locals and control flow are elaborated. Parameters and arguments follow the declaration-family substitution rules. A fragment can use the caller's places, labels, arithmetic mode and refusal continuation. A file can expand fragments visible through its direct imports and their public imports. A fragment can expand another visible fragment. Recursive expansion is rejected at the recursive use. Within an assembly leaf, an ordinary `|` line retains its assembler text exactly. In a family, static expansion or fragment, start a line with `|>` to substitute a braced integer or identifier. With `width` bound to 16, `|> movq ${width}, %[result]` uses the immediate `$16`. Bare assembler words are literal. Inside an assembly leaf, an `instructions` header also accepts indented lines with literal registers and punctuation. Those lines keep their operands and comments even when a name matches a template parameter. An `expand` call inside the block uses the enclosing template bindings for the fragment name and its arguments. An optional register role in that header, such as `instructions sum:%xmm0`, substitutes the literal register for a whole operand named `@sum` in the block. A marked role can also occupy a complete component in an address such as `(%rax,@index,4)` or a brace suffix such as `@sum{@mask}`. With `instructions .. sum:%xmm0`, a bare `sum` operand also names that register. Write `sum:!%xmm0` to declare `xmm0` as a clobber of the current target at the same time. [Register roles](../../core/spec/SPEC.md#native-assembly) A bare parameter named `instructions` still substitutes as usual. [Assembly templates](../../core/tools/native.md) Execution and native-library exports use the owning procedure's existing frame.

In a logical function, a visible statement fragment can occupy a whole row as `Name(args...)` or `Name arg ...`. Use `Name()` for no arguments. In the parenthesized form, separate arguments with commas as in `expand Name(args...)`. In the spaced form, the first argument is a name, literal or forwarded `..`. A bracketed literal table can come first if another argument follows on the same row and the call has an indented body. For example, `Cases [4 8] bits width` selects rows that match `width`. `EachBit(i, mask)` and `EachBit i mask` enter the body once per selected bit.

Ordinary procedure names, local functions, instructions, labels and match arms retain their usual meaning. A bare static binding takes precedence over an implicit fragment call in its scope. A braced-only parameter leaves the bare name available. Use `expand` for a shared or computed name, in a catalogue or assembly row, and in reusable templates where a client’s procedure could shadow the fragment. All forms use the same capture, local-name and source-location rules.


An `asm fragment` or an `instructions` block in an assembly declaration or assembly fragment can select source rows. Each instruction block introduces a scope and inherits the enclosing bindings, including those of a declaration family. A selected `expand` call receives its enclosing bindings, and an inactive branch makes no calls. At each scope’s margin, `static for` visits a literal list, range or named table in order. A parameter may supply a literal list or a table name from the expanded module, including its imports. `static if` and `static else` use the same condition and indentation rules as in a procedure. `static let` binds a checked unsigned word or a code member’s name for subsequent siblings in that scope. Nested selectors can use the enclosing bindings. In an `instructions` block, including rows supplied by a fragment, a bound `{name}` interpolates even after an immediate marker such as `#`. Register roles, named operands and unbound braces retain their machine syntax. Call the fragment with `expand`. See the [native assembly guide](../../core/tools/native.md) for a complete example.

Families, fragments and static loops accept both `name` and `{name}`
as parameters. A bare parameter replaces whole occurrences of `name`
and supplies interpolations such as `prefix_{name}` unless a braced
binding is in scope. A braced parameter replaces only `{name}`,
including inside longer names. Parameter names in the same header
must be distinct even after removing the braces.

An `expand` or `instantiate` call can use a single complete argument
`..` in either the parenthesized or bare form. The operands before
the marker bind the leading parameters, and the operands after it
bind the trailing parameters. The reader supplies each intervening
formal spelling at the marker, in declaration order. The span can be
empty. Commas separate parenthesized operands. In a bare suffix each
attached group is one operand. Put a multi-token expression with spaces
in parentheses. A range inside an expression belongs to that operand.

Each supplied name has the same meaning as writing its spelling
at the invocation. This applies to ordinary and braced parameters,
nested expansions, generated declarations and captured inputs.
A supplied value is evaluated in order with the other captured
inputs, before the fragment’s statements and its `..body` splice.
[Template examples](../SYNTAX.md#forward-template-arguments)

In a logical procedure, `static bytes SYMBOL` or `static bytes SYMBOL as LOCAL`
introduces a read-only `bytes` view in the current lexical scope.
The [package](../../core/design/packages.md#compute-a-shared-byte-array-at-build-time)
supplies the symbol and extent. Ordinary byte access, subview and loan
rules apply. A capture creates no new return lifetime.

In a logical body, `static for field in Limits` visits the fields of
a visible product in declaration order. `static for (field, index) in
Limits` also binds the zero-based position. Write the declaration name
even for a generic record. Its field names are independent of type
arguments. Substituted accesses use the types and permissions of their
actual places. Enumeration does not reveal private layouts, select a
variant case, or inspect a type parameter. A code family of the same
name takes precedence.

One bare parameter takes each literal cell as a row. For example,
`static for field in [start count]` selects `start` and then `count`.
Commas between these cells are optional, including across lines of a
continued list. In `static for name mode in [fast 1, exact 2]`, spaces
separate names and cells, and commas separate the two-cell rows. This binds the same rows as
`static for (name, mode) in [(fast, 1), (exact, 2)]`.
A grouped header also works with `static expand` and named tables.
An indexed cell or a quoted string still occupies one position.
An indexed place such as `rows[cursor].value` is resolved at each use in
the selected statements. Nested static tables can forward that cell. A
change to `cursor` between two uses changes which row the second selects.

A static range such as `static for i in 1..4` binds one name to
the decimal integers 1, 2 and 3 in order. As in an ordinary count loop,
the lower bound defaults to zero and the upper bound is exclusive.
Either bound can be an integer, a static binding, a code such as
`Span::First`, a property such as `Color.len`, or an expression such as
`(width / 2)`. The bounds read the enclosing scope in source order.
Computed bounds follow the word arithmetic and conditional evaluation
rules of a static initializer. For example, `static for i in 1..Color.len`
skips ordinal zero, regardless of the family's assigned integers.
A start at or above the limit produces no rows. In
`static for pos, i in 1..4`, the row position `pos` still starts at zero.
The same selection works in declaration loops and `static expand`.

In a logical procedure, `.(static for i in ..4 => base + i)` supplies
the four operands of a positional constructor. A fixed array can use
`[static for i in ..4 => base + i]`. A value call can use
`target(static for field in Names => read(field)?)?` to supply one
positional argument per row. A local byte table can
use `let rows:bytes[] = [static for n in ..4 => data[n,1]]`.
The selection, expression and closing delimiter occupy one physical
line. Element templates cannot nest. The expression supplies the entire
list, one operand per row in selection order. Calls, constructors and
tables apply their usual arity, type and loan rules. Each selected expression is evaluated in turn, and
a refusal prevents later operands from running. An empty selection
emits no operands. A nested selection's binders go out of scope at
the closing delimiter.

In a logical procedure body, `{(` begins a computed word. After static
substitution the expression through the closing `}` must contain only
integer literals, parentheses, `Family.len` for a selected code family
and binary `+`, `-`, `*`, `/` or `%`. As for array dimensions, arithmetic
is exact and division truncates toward zero. A zero divisor or a final
result outside 0 through 2⁶⁴ − 1 is an error. The decimal digits form
a literal such as `{(4 * i)}` or a suffix of an adjacent name such as
`w{(i - 1 + 4) % 4}`. An excluded branch contributes no expression. [Expression and suffix proof](../../proofs/lean/ViveProofs/Parser/Layout/StaticWord.lean)

In an unparenthesized selection, a comma after the first binder assigns
it the zero-based position of each row. For `static for i, field factor
in [hi 2, lo 4]`, the first expansion binds `i` to 0, `field` to `hi`
and `factor` to 2. The second binds those names to 1, `lo` and 4.
The same rule applies to `static expand`, named tables and counted
ranges. A position counts declaration order, even when the assigned
code values are sparse. The duplicate-name rule includes the index.

In a `static for` or `static expand` row, a bare `_` occupies one
position without binding a name. It may repeat. Named columns must
be distinct. These rules apply in declarations, derived code tables
and procedure bodies. Each row still has the full declared width.

For example, `static for {field} in Limits` followed by
`target.{field} = field` assigns the caller's value named `field` to
each selected member. The [field operations](../SYNTAX.md#visit-and-copy-record-fields)
use braced loop parameters to preserve names supplied by the caller.

An inner static loop reads its selector in the enclosing scope.
Its binders keep their names. Given `static n := 3`, the body of
`static for n in ..n` receives 0, 1 and 2 in turn. This also applies
in declaration families, generated tables, code families and assembly
fragments. In `static for {n} in ..{n}`,
the outer `{n}` supplies the limit. Within the body, the braced
binder shadows only the braced spelling. After `static {n} := 9`
and `static n := 3`, `{n}` is still 9 and `n` is 3. Dedenting
restores the outer bindings. A literal list can refer to outer parameters.
A named static table resolves symbolic cells at each use. For a cell
named `amount` inside `static amount := 3`, both a loop over the table
and an inline operand selection receive 3. Outside that scope the same
cell can refer to a runtime place named `amount`. In a fragment or
generated procedure a cell can name a template parameter. The selector
uses that invocation's argument, retaining any private places, before
applying the active static bindings. In the table cells `T.len`,
`T::member` and `items[i]`, the names resolve as they do in a
literal list at the selector. A forwarded list, grouped expression
or projected path occupies one cell.
For example, `.(static for field in [p.y p.x] => field)` supplies
`p.y` followed by `p.x` as constructor operands.
Code-family members keep their spelling even if an outer parameter
has the same name.

An unmarked family or fragment parameter substitutes its argument at each
use. Enclose an expression in parentheses to supply it as one argument,
as in `expand Set dst (next(edit counter)?)`. Substitution preserves the
parentheses, token boundaries and private names, including through `..`.
The expanded expression is parsed at its use and evaluated each time that
use is reached. A skipped branch does not evaluate it. When the first
argument is a grouped expression, use a parenthesized argument list,
as in `expand SetFrom((next(edit counter)?), dst)`.

A fragment parameter with an annotation receives one value in a private place.
Use `:expr` for an inferred `:=` initializer. For `:T`, an unmarked
parameter named `T` supplies the type. Otherwise `T` names a type in
scope, even if a captured value has that name. Bind the value as
an ordinary `let name:T = argument`. A named alias can denote a compound
type. Initialize all marked parameters in argument order before the first
statement or `..body`. Each use of the parameter in the fragment
refers to that place. A refusal during initialization takes the
caller’s current refusal continuation. Owner transfer, loans and
cleanup follow ordinary initializer and statement rules.

In `expand F(dst, value + 1, get(src, i)?)`, commas separate
arguments outside nested groups and generic calls. In the bare form
`expand F dst (value + 1) get(src, i)?`, enclose a nonfinal marked
argument if it contains spaces outside a group. The final marked
argument may extend to the end of the line. The caller’s lexical
scope supplies the names in each expression after static substitution.

After its parameters, a statement fragment may list private names
separated by spaces or commas. Each expansion gets fresh names. A
`local key` declaration replaces `key` and `{key}` in the fragment's
own lines. When `key` names a private place, the bare member in
`row.key` or `Code::key` keeps its literal spelling. In a call,
`key: key` labels the private value with its authored name. In a
declaration, `key:word` types the private place.
[Private names and labels](../../proofs/lean/ViveProofs/Parser/Family/Fragment/Locals.lean)
This rule excludes parameters and explicitly composed names. An enclosing
static binder of that same private name can supply a member name in its
scope. The `..` in a range or forwarded input does not
introduce a member. With `local {key}`, bare `key` retains its
ordinary meaning.
A private key at the start of a name can take a literal or interpolated
suffix. For example, `{key}_{i}` with `i = 0` and `{key}_0` designate
the same private place in that invocation. The registered key ends
before the suffix, even when the suffix begins with a digit. Passing
such a name to another fragment preserves that boundary.
All parameters and locals must be distinct after removing braces.

With `local ..`, add the distinct bare names introduced in the
fragment's logical rows. A parenthesized initializer can continue on
the next physical line. This includes a simple group of names before
`=` or `:=`, a typed group such as `a b:T := value`, a chain of
assignments, every comma-separated group in a `let`,
an initialized `using`, `place name = path`, `static let` and named
loop binders. An inline conditional can introduce such a statement.
Both branches contribute names. A `set` traversal item reuses its
place. The wildcard excludes `_`, parameters and explicit locals in
either spelling. It can occur once anywhere in the local list. Each
inferred name behaves like a bare name listed there. Label names,
field selections, indexed stores, composed names, calls and the
caller's `..body` contribute no implicit names. List additional
private names explicitly or make caller-visible names parameters.

An implicit private assignment names one place across branches.
`let`, `:=` and `using` introduce lexical bindings. A `static for`,
`static expand` or `static let` can bind a private compile-time name.
Local functions, including those with private names, resolve in their
lexical scope. This applies to expression calls, `try` conditions,
and calls restricted by `isolated` or `permit`. Captured places
follow the explicit operands. A restriction applies to the selected
function even if an outer function has the same name.
A nested expansion can receive a private name, including in an indexed
place. The caller's arguments and block keep their own bindings.
Private locals require an `fn` or embedded `surface frame` body, with
its ordinary scope, loan and cleanup rules.

Write `..body` on a line of its own inside a statement fragment to
put an indented caller block there. The fragment may contain one such
line. In assembly, static selection may emit that line at most once.
Each invocation must then supply a nonempty block. Names inside
the block come from the caller. Fragment parameters are substituted
in the fragment’s own lines only. The block inherits the surrounding
control flow, so an early return or refusal can bypass later
statements. Nest another invocation in the caller’s block to compose
two operations. Recursion from the fragment definition remains an error.

Without `..body`, a block following `expand` continues the last
block opened by the fragment. The [set-bit traversal](../SYNTAX.md#build-a-record-that-owns-several-collections)
uses this to keep the loop body at the call site.

A family or fragment argument can be an ordered table on one line.
Use the same rows as in a static loop. In `expand VisitLabels emit row ["begin" first, "end" last]`,
a space separates the label and field, and a comma separates the two
rows. With one column, `[first last]` supplies two rows. `[]` supplies
zero rows. Between bare arguments a space before `[` introduces a table.
An attached `[` indexes the preceding place. The first row determines whether every row uses
parentheses. The consuming loop checks each row against its binders. A [package](../../core/design/packages.md#publish-source-templates)
publishes named templates from each selected file and the files it
re-exports. A private import does not publish templates. Consumers get
the same definitions through a compiled archive.
[Field operations](../SYNTAX.md#visit-and-copy-record-fields)

In an indented logical procedure, `nameof(row.field)` supplies the exact
field spelling as an immutable byte literal. The argument must be a named
record place followed by one or more visible fields. For example,
`nameof(row.stats.mean)` supplies `"mean"` after checking the whole path
against the declared types. No value is read. An explicit callable or
record constructor named `nameof` takes precedence. A static loop can
supply the field name in an authored order.

```text
record Limits<T> low:T high:T derive copy forget
codes Label lookup label_id
  low high
end

fn labels<T>(limits:ref<Limits<T>>) -> result:word
  n = 0
  static for field in [high, low]
    n = n * 10 + label_id(nameof(limits.field))?
  return n
```

A static loop can bind tuple rows, as in `static for (width, layout) in [(2,u16le), (4,u32le)]`. Each row substitutes its literal or symbol into the body at compile time. Each instance keeps its own lexical scope. For a multiline declaration family, end the first line with the opening bracket and start the final line with the closing bracket. Quoted row values use ordinary UTF-8 and byte escapes.

In a logical procedure, `static expand` accepts the same rows and
bindings as `static for`. It inserts each copy in the current lexical
scope. Declarations and refusal handlers remain visible to later
rows and to the statements after the expansion. Inner blocks keep
their normal scopes. Use distinct names for generated declarations.
The [pin example](../../core/tests/integration/allocators/pins.vive)
installs a cleanup after each successful acquisition. If the second
acquisition fails, the first pin is released.

A row can supply a floating literal such as `1.25` or a dotted place such as `arg.stamp`. Substitution retains the literal spelling or the full symbol as one token. A code selected with `::` takes a member name or `*`. A qualified member and its projection, such as `Span::Last.stop` or `Span::Last.mask`, form one cell or template argument. [Row binding](../../core/Vive/Surface/Frame/Family/Binding.lean)

Static substitution accepts a symbolic cell or wildcard
for a bare member in `row.field`, `Code::field` or `field: value`.
Other cells leave that name as written. In `static for bits in [4]`, `value.bits[..bits]`
reads the low four bits. The same rule applies to static directives,
generated procedures and expanded fragments.
`row.{field}` explicitly substitutes the cell.
[Member substitution](../../proofs/lean/ViveProofs/Parser/Layout/Template/Binding.lean)

Inside a literal family table, the brackets delimit the rows across physical lines. A comma separates successive rows and can precede a line break between tuple cells. In a procedure body the first or last cell can share its line with the adjacent bracket. At declaration level a multiline header ends the first line with `[` and begins the closing line with `]`. A trailing comma is allowed when the first row starts after the opening line and the closing bracket follows on its own line. Indentation after the table resumes from the header.

Block comments in template declarations, tables and bodies can contain apparent brackets and import lines. The prepasses mask the full lexical comment while retaining each line break and scalar column, so only visible tokens delimit the table or introduce declarations. [Comment interval proof](../../proofs/lean/ViveProofs/CoreSyntax/Comments/Region.lean)

For an indented declaration template, the first content row determines the indentation. A left-margin `#` or `//` comment between indented members belongs to the template. A trailing comment before the next module-level declaration retains its original site. [Template extent](../../proofs/lean/ViveProofs/Parser/Family/Block/Read.lean)

A static declaration template can bind the precision in `private ambient scale_{p} p.native_expr x0*x1` from `static for p in [f32,f64]`. Expansion supplies a concrete precision and a distinct procedure name for each instance, for example when the procedure is named `scale_{p}`. A template provider effect can also include the parameter in its name. [Template grammar](grammar.ebnf)

`static for shift in [4,2,1]` instantiates a scoped body for each listed literal or named place. A statement such as `drop key, pair, needle` releases its places in the written order.

A static family can use a qualified operation name, such as `buffer.put`, wherever a row supplies a symbol. The substituted operation resolves normally in its defining scope. A named declaration family, such as `family AnnexB(codec)`, has an indented body of declarations. `instantiate AnnexB(hevc)` emits those declarations in the instantiating module using the same symbol and `{parameter}` substitutions as a static row. Imports expose the families of the named file and those it re-exports. The instantiating module owns the generated procedures, records and host leaves. A change to an imported family invalidates its consumers through the ordinary module dependency.

A named family can contain declaration-level `static for` loops. At instantiation, each loop reads its collection from the visible imports and earlier declarations at the use site. A parameter can supply a collection name or a literal list of rows. Range bounds and row values resolve in the enclosing scope before the loop's binders shadow those names. The enclosing bindings resume after the loop. Generated declarations retain their defining file and row, including across imports.

A module-level `static for` can contain `instantiate` and nested `static for` declarations at the indentation of its first member. Each inner row can use a bare outer parameter as a value. Its own parameters shadow outer names within that copy. The compiler substitutes the active bindings in the application, then expands the chosen family's own template. The family uses its defining arithmetic mode. Every declaration loop restores its incoming arithmetic mode after the last row. Each loop may take an explicit list or select an earlier or imported table or code family visible to the outermost loop. In a nested declaration or code projection, a bare name after `in` uses its binding in the enclosing row, if present. The compiler resolves that name once and checks the selected collection's arity before binding the inner row. A selector bound by the enclosing row takes precedence over a global collection of the same name. [Nested declaration example](../../core/design/packages.md#share-a-private-helper-across-modules)

Family and fragment names and their parameters are ordinary identifiers. A parameterless declaration family `family Probe()` is instantiated with `instantiate Probe()`. In a template, `expand Write_{op}({group}::{member})` substitutes the fragment name and qualified argument before expansion. In a procedure’s static loop, a fragment argument can carry an interpolated name or a qualified code with interpolation on either side of `::`. Its adjacent pieces retain their spelling until the loop substitutes its bindings. [Header and application derivations](../../proofs/lean/ViveProofs/Parser/Family/Grammar/Declared.lean)

An unmarked text argument of `instantiate` or `expand` can contain
comma-separated groups within parentheses. Each group has at least one
token, with balanced brackets and the original token order. In
`instantiate Named offset (base:word, delta:u8)`, the final argument
supplies a complete mixed input list. A comma after the closing parenthesis
separates template arguments. If the family's last line opens a declaration
header, indented statements at the instantiation site supply its body and
keep their local source positions. [Example](../SYNTAX.md#pass-a-mixed-input-list-through-a-template)

A family argument can also be an indexed path such as `rows[i].counts[0]`.
Each index must be a name or an integer literal. The compiler substitutes
the path at each use. If the fragment changes `i`, later uses see the new
index. Copy `i` to a separate local before expansion to keep the selection
fixed. Ordinary field permissions and bounds checks apply at each use.

A declaration family or statement fragment can give trailing text
parameters defaults with `=`.
For example, `family Pool Entry Fresh=(Entry(..0))` lets the caller
write `instantiate Pool Row` or `instantiate Pool Row (new_row()?)`.
Defaults use the same text arguments as an instantiation. The reader
binds explicit operands first and expands the omitted suffix from left
to right. A default can refer to an earlier parameter, including one
that used its own default. Required parameters precede defaulted ones.
An explicit `..` forwards names across the whole parameter list, including
parameters with defaults. Statement fragments keep their required inputs.

The expansion retains parentheses, quoted literals and normal name
visibility. A constructor in a default runs only where the generated
procedure uses it. In a fragment, a reference to an earlier captured
parameter uses the value saved at the invocation. Forwarding that
reference through another default retains its private binding. No
default gives access to a private field.

For example, the same fragment can update a record or a selected field of
a mutable view.

```text
fragment Count(row)
  row.visits += 1
```

Write `expand Count(total)` or `expand Count(rows[i])`. Each field update
takes effect immediately, even if a later statement faults. An
[`edit.call` on a mutable view](../../core/spec/SPEC.md#editing-and-forwarding-a-mutable-child) writes
its snapshot back only on an ordinary exit.

A declaration family starts in the [word arithmetic mode](#select-word-arithmetic-and-floating-precision) in effect at its definition. To change the mode of declarations following a loop, write the arithmetic directive after the loop. For example, a family defined under `arithmetic wrapping` computes `0 - 1` as the maximum word even when the importing file uses checked arithmetic. A directive inside the family applies to subsequent declarations in that instance. After instantiation, the importing module resumes its own mode. A statement fragment uses the mode of the procedure that expands it. [Importer and family cases](../../core/tests/integration/source_forms/logical_calls/native_templates.py)

Write `static name := expression` or `static let name = expression` to bind an unsigned word, a code member’s name or a byte literal. Both forms work in logical procedures, declaration families, generated tables, projected codes and assembly directives. In either form, `{name}` restricts substitution to explicit interpolation. The initializer can refer to enclosing template parameters and earlier static bindings. The binding is visible to the following statements at the same or deeper indentation, up to the end of the enclosing block. An inner binding can shadow a name and use its outer value in the initializer. This substitution adds no runtime scope or storage.

A whole quoted initializer such as `static marker := "A\0é"` supplies the
same byte literal at each use. The binding checks its spelling and opens
no loan. A byte literal’s `.len` and `.stride` are constant in static
expressions. For this marker, `static n := marker.len` binds 4 and
`marker.stride` is 1. A call that uses `marker` as a view follows the
ordinary rules for a literal argument.

In a static expression, `Family.len` counts the members of a visible
code family. The count is independent of their assigned integers.
For `codes Level = First=8 Last=3`, `static n := Level.len` binds 2.
Static rows can supply the whole property. Inside
`static for prop in [Level.len u8.max]`, `static n := prop` binds 2
in the first copy and 255 in the second. A number bound to `len`
leaves `Level.len` unchanged.
A bare name after `.` or `::`, or before a single label colon, accepts
a symbolic alias. After `static Last := 1`, `maskof(Level, Last: Last)`
sets bit 3. Use explicit interpolation to include a number in a spelling,
as in `Level::Item{i}`.

The word initializer uses the expression grammar of a logical procedure. It admits integer and Boolean literals, word operators, nested `if … then … else …`, and membership in sets and intervals. For example, `x in Op::[Read Write]` compares with two assigned values and `x in Op::*` uses the full family. An evaluated step must fit in an unsigned 64-bit word. Explicit wrapping operators retain their usual meaning. A file's arithmetic mode does not change this rule. The reader parses both conditional arms, then evaluates only the selected arm. `&&` and `||` short-circuit. An evaluated path cannot read a runtime value or call a procedure.

An initializer can read the [numeric properties](#fixed-integers-and-ranges)
of a built-in type after substitution of enclosing static bindings.
For example, if a row binds `T` to `u16`, `T.bit_width` is 16. The
result must fit a word. Use `i64.min.bits` or `f32.nan.bits` to read
the encoding of a negative integer or a floating endpoint. Runtime
places, type aliases and unbound generic parameters are outside this scope.

After row substitution, a qualified code member such as `Op::Copy`
supplies its assigned value. Its `.mask` requires a value below 64.
A reference such as `Opcode::{name}.kind` reads that member’s unsigned
column and checks its declared width. Resolve these names before evaluating
the expression. Byte and floating columns cannot supply a static word.

[Code masks](#share-named-integer-codes) are also static word expressions.
With the `Level` declaration above, `maskof(Level)` and
`maskof(Level First Last)` both yield 264. Each selected member must
fit a word mask even if its condition is zero. Conditions use the
static word rules. A skipped `maskof` does not look up its family.
[Static mask proof](../../proofs/lean/ViveProofs/Parser/Layout/Static/Mask.lean)

As a whole initializer, `static let name = nameof(Family, expression)`
binds the spelling of the member with that value. The expression must
be a static word. A tag absent from the family is an expansion error.
The binding has the same scope as a numeric binding. This form also
applies in assembly fragments and projected code rows.

Inside a procedure, `static if expression` uses the same constant word rules as `static let`. An optional `static else` must be the next sibling at the same indentation. Both bodies are indented. A nonzero value selects the first body. Zero selects the `static else` body, if present. Only the selected statements enter the enclosing scope and undergo type checking. A plain `else` pairs with a run-time `if` after expansion. Boolean literals and comparisons yield zero or one.

At module scope a static family accepts symbol, word or quoted byte-string rows, substitutes whole parameters and explicit `{parameter}` fragments, and exposes the resulting ordinary declarations.

At the declaration margin of a static loop or named family, `static let` and
`static if` use the same expression rules and the preceding code families.
Each arm has its own bindings and restores the incoming arithmetic mode on
exit. A module loop can select which `instantiate` rows to emit. The body of
a named family still excludes module directives. A deeper directive inside a
procedure belongs to that procedure.

### Read and write packed fields

In `bytes<L>` and `mutbytes<L>`, `L` is a fixed unsigned or floating
byte layout. For width `w` and byte extent `b`, `src.len` is the integer
quotient `b / w`. In `src[i]` the index counts complete fields. The
access requires `i < src.len`, including in a wrapping context, and
starts at byte `i * w`. A window must fit in the complete-field count.
`src.bytes` exposes the full byte extent, including any incomplete tail.
Use `src.u24be` as a view value to choose a layout. In the explicit
access `src.u24be[at]`, `at` is a byte offset. A mutable argument can
be borrowed for reading under the same layout.
An [anchored position](../../core/spec/SPEC.md#positions-in-mutable-bytes)
keeps that layout and the descriptor's permissions.

A visible alias of a scalar byte layout can select whole cells of an
octet sequence. After `type Samples = bytes<u24be>`, `src.Samples[i]`
reads the cell beginning at `3 * i`. A window `src.Samples[i,n]` counts
cells. An alias selects the interpretation of the bytes. The receiver
supplies the extent and the permission to edit. This also holds for
contiguous `u8` storage in fixed arrays, buffers, views and record
fields. The complete view retains any trailing bytes. Its `.len`
counts only whole cells. Reading `.stride` still evaluates the receiver
and checks its windows, even when the element width is constant.
A field declared on a record or packet takes precedence over an alias
with the same spelling.

For a fixed scalar byte layout, `@` at the start of a single index
selects a byte offset for the whole expression. With `LE32` visible,
`src.LE32[@pos + stride]` reads at byte `pos + stride`. With
`row:LE32`, `row[@pos]` starts at byte `pos` and `row[pos]` at byte
`4 * pos`. The offset is relative to the selected view and may be
unaligned. For byte extent `b`, width `w` and offset `p`, the field fits
when `p <= b` and `w <= b - p`. A short field refuses. Reads and writes
retain the selected layout, permissions and evaluation order. A bare
byte view or a whole packet needs a scalar layout before it can use `@`.

The receiver may be a fixed octet array in an indexed row.
`rows[i].data.Samples[j]` reads the value of the array selected before
`j` runs. An assignment captures the row coordinate and then the
field offset. A compound assignment reads the previous cell before
evaluating the right-hand side. On refusal, earlier edits remain
visible and a failed field write changes no bytes.

A `packed` declaration binds a layout name and one or more distinct
field names. In `packed Packet words:u32le stamp:u16be[3]`, the
`words` projection starts at byte zero. It is a `bytes<u32le>` view
with checked ordinal indexing, even in wrapping arithmetic. The
`stamp` field is a scalar at byte offset 3. The offset in a declaration
is an unsigned decimal word literal. Both forms admit the unsigned
and floating packed layouts. A field name must be distinct from
`len`, `bytes`, `stride` and the scalar layout names.

`bytes<Packet>` and `mutbytes<Packet>` have a byte extent, byte
windows and byte stride 1. The declared layout follows the view
through calls and returns. A window uses the units of its immediate
parent. `src[start,count].words` selects whole words from a byte window.
`src.words[start,count]` selects a window measured in words.
In `src[start,count].words[i,n]`, the first window must fit before
either `i` or `n` is read. A call argument ending in a byte window
saves its bounds and checks the conversion to bytes before evaluating
later arguments. The call checks the saved interval against the held
receiver after evaluating all arguments. A later edit to a bound does
not change the requested interval. A word `span` can be passed by
binding the window to a local first.

A loop such as `for i, value in src[start,count].words` opens the
byte window once, before evaluating any `over` bounds. Its indices
are relative to that window. The default limit counts complete words.
A final `.bytes` projection visits every byte of the selected extent.
An early exit skips later reads but still requires the window to fit.

Each selection checks only the requested field. Reads observe earlier
writes through overlapping fields. Indexed fields also lend their typed
views in the usual shared or exclusive mode. A declared product member keeps
its meaning when its name matches a packed member. A module that
imports the declaration can use the layout in its own view parameters.
[Named layouts](../SYNTAX.md#read-or-edit-packed-fields-in-place)

In `data[start()?,count][i] += delta`, Vive opens the window once,
then reads and updates cell `i` inside it. Evaluate a separate read
of the parent before opening an exclusive window, or give the window
a name and read from it. Without an explicit window,
`data[0] = data[1]` can read the parent before the write.

In `copy(data[..cut], edit data[cut,1])?`, the windows meet at
the same field boundary. If the second count edits `cut`, both
windows still use the earlier boundary. Later arguments see the
edit. [Worked call](../../core/tests/integration/object_views/access.vive)

A literal table can derive row boundaries for a logical caller. For example, `private table octets u8 offsets ends u16` defines ordinary private lookup procedures for the payload and its endpoints. Consecutive endpoint lookups delimit one encoded fragment. [Core literal tables](../../core/spec/SPEC.md#vc-016)

A [numeric table](../../core/design/packages.md#attach-attributes-to-named-codes)
uses the zero-based row index as its key. With `table Price` and
`columns unit:f32 group:u16`, each row supplies both values.
`Price.unit[i]` returns an `f32` and `Price.group[i]` returns a word.
When `Price` names neither a place nor a code family, these expressions
select the visible numeric tables `Price_unit` and `Price_group`.
`table Rate f64` accepts several values on one line. Each value takes
one index. Floating cells round directly to the declared precision.
`private table` keeps the generated names in their defining file.
Source and compiled imports preserve the column types and visibility.

A visible immutable table admits `table[index]` as an expression. The index is evaluated once. An out-of-range read takes the refusal continuation before publishing the destination. `for value in table.rows[index]` reads consecutive elements between the two declared row offsets in order. An empty row runs no iterations. An invalid row refuses before entering the body. Ordinary loop transfers and effects in the body apply as usual.

[Packed reads](../SYNTAX.md#read-or-edit-packed-fields-in-place) accept byte
views, octet slices, initialized octet buffers and arrays, shared references
to them, and typed octet views. An indexed packed read returns a word. Normal
indexing still returns the declared element type. A packed write requires an
editable array, buffer or view. With no explicit window, an assignment
evaluates its index and right side before borrowing the destination for writing.

In `data[first,count].u16be[i]`, the caller first checks the entire
`count`-byte window. Only if it fits does the caller evaluate `i` and
check the field. The offset is measured in bytes from the start of the
window. A compound assignment evaluates its coordinates once. The window
stays borrowed through the access. The same rules apply to a field of an
addressable record.

In a logical procedure, `data.f32le[at]` reads a binary32 value at byte
offset `at`, and `data.f64be[at] = value` stores a binary64 value in
big-endian order. Both precisions support either order. The packed field
transfers the IEEE payload exactly, including signaling NaNs and negative
zero, through the corresponding unsigned layout. Unaligned positions
are allowed. The selector, byte offset and stored expression each run
once in source order. A short field takes the current refusal edge.

Use `data.f32(order)[offset]` for a runtime order, `for x in data.f32le`
to visit the complete four-byte fields, or `read data[at] f32le(x) f64be(y)`
to read consecutive fields. The same layouts apply to `write`.
The inferred locals have the precision of the selected field. Array
fields named `f32le` or `f64be` keep their ordinary indexed access.
[Packed float example](../../core/tests/integration/source_forms/logical_calls/packed.py)

A packed byte access can select its byte order at runtime with `src.u32(order)[offset]`. Zero selects little endian. Indexing an owner addresses words. A call can borrow a projected field with `&record.field`. A borrowed return follows the caller’s declared origin through the projected argument. [Logical output and native caller fixture](../../core/tests/integration/source_forms/logical_calls/packed.py)

For a mutable byte view, `dst.write(at, src)?` copies bytes in ascending source order and returns the first unwritten offset. An offset past the end refuses before writing. A short destination retains the prefix that fit and takes the ordinary refusal edge. An empty source succeeds at any offset through the end of the view. Byte literals use their exact decoded bytes, including embedded zeroes.

A field sequence reads or writes consecutive packed words beginning at a byte offset. For example, `read src[at] u16le(channels) u32le(rate, average)` reads two, four and four bytes into those places. `write dst[at] u16le(channels) u32le(rate, average)` writes the same layout. The frontend evaluates the starting offset once, even when a read later replaces that place. Each field is checked before publication. A short buffer takes the current refusal continuation and retains all earlier complete fields. A read destination must be a writable word place. An unannotated local destination acquires the word type from the layout.

An editable word offset, as in `read src[edit pos] u8(tag) u16be(size)`, advances by the width of each field immediately after that access succeeds. If the second field is short, the caller sees the first field and its updated cursor. A write value observes the cursor at its own field. A read destination must be distinct from the edited cursor.

## Implemented scalar development profile

**Scalar-0** is the value-function profile of `./surface/vive`. A body can use nominal word domains, `Bool`, records, alternatives, control flow and provider-backed resources. The selected *entry* determines how a caller supplies arguments and receives the result. A scalar entry can match a structured helper result internally and still return one scalar. Use the [typed CPU profile](#typed-cpu-programs) for logical procedures with explicit layouts or returned loans.

### Choose the entry and its caller

| Command | Input and result contract |
| --- | --- |
| `check FILE` | Checks the whole module. For value functions, `--core-library` also checks the selected dependency. Read the `core_admission` field to see whether the generated client underwent Core checking. |
| `api FILE` | Reports the module’s public contracts and declared named sums. Add `--entry NAME` for one public function, its required numeric domains and the ordered definitions of its named input and result sums. A private or unknown name fails selection. |
| `emit-core`, `run`, `build` | Bind scalar arguments from `--inputs` to a generated Core `main` with a scalar result. `emit-core` produces inspectable source and optional maps. `run` admits and interprets the graph. `build` admits it and compiles a native observation executable. |
| `run` with views or structured values | Calls the checked export in Reference. A value function may take copyable values, `view data:Bytes`, `edit data:Bytes` and `view data:Words`. Pass [byte pairs or words](../BUILDING.md#pass-inputs-to-an-entry). Editable buffers appear in `mutableBytes` in argument order on success and on a trap. Copyable inputs and results share the same JSON representation. A record uses its declared field names. A `Result` or sum uses the constructor name in `tag` and an array of its active values in `payload`. Either alternative of a `Result` is a successful return. |
| `emit-core-export` | Generates a procedure taking arguments at call time. Its default name is `surface_export`. Set [an explicit name](#s-export-001) or select a [group of exports](#s-export-002). See [host admission](#vc-013) for structured arguments and results. |
| `build-lib` | Packages a callable shared library, headers and interface metadata. See the [bundle contract](#s-build-002) and [build and export guide](../BUILDING.md). |

The `api` response includes the profile, module and canonical contract fingerprint. The selected fingerprint depends on the public types reachable from that entry. Reordering a named result’s alternatives changes its tags and fingerprint. Unrelated declarations and function bodies fall outside that fingerprint. The checker still validates the full module. For package discovery, [S-TOOL-002](#s-tool-002) describes the logical signatures exposed by source and compiled archives.

### Interpret a standalone outcome

The generated `main` checks domain bounds on its bound inputs. It resolves Core provider imports relative to the generated unit and receives no foreign grants. A scalar trap exits through a private terminal Core `err` edge. Surface code has no handler for this edge.

| Caller | Observable trap |
| --- | --- |
| `./surface/vive run` | Reports `{"status":"trap"}` and exits with status 1. |
| Executable produced by `./surface/vive build` | Reports a Core observation with `status: err`. Its process exits with status 0 after reporting a completed observation. |
| C caller of the direct scalar export | Receives `false`. Its result slot retains its incoming bits. |

Transport errors, tool failures and timeouts have their own diagnostics. The standalone executable links the Core runtime and includes observation support at `-O0`, `-O2` or [`-Os`](#s-build-001). Include those costs when reporting the artifact size. The [driver](../../core/Vive/Surface/Driver/Native.lean) uses the [pinned Lean toolchain](../../core/lean-toolchain) and the host C toolchain.

### Read a callable result

For a scalar signature, Core’s `nativeC export` checks the procedure and emits the C entry. Word parameters follow Surface declaration order. Each output pointer must designate valid, aligned, writable storage. The return flag records whether the entry produced an ordinary result. A trap returns `false` and preserves every output. A direct pure scalar export needs the runtime headers only.

| Source result | Outputs on an ordinary return (`true`) |
| --- | --- |
| Scalar or `Bool` | One `uint64_t *result`. A successful `Bool` value of `false` writes zero. |
| `Result[A,B]` with scalar payloads | Two distinct pointers in tag, payload order. `Ok(value)` publishes `0, value`. `Err(error)` publishes `1, error`. |
| Closed nominal `sum` | A tag in declaration order, followed by enough words for the largest alternative. Inactive words are zero. |

[Result rules](#s-result-001) cover scalar helpers inside payloads, exact-contract forwarding, exhaustive matches, copyable locals and postfix propagation of an exact error. [Named alternatives](#s-outcome-001) support contextual construction, forwarding, local copies, whole-value assignment and exhaustive matching. A helper MUST have a distinct name from the alternatives of its return type, including `Ok` and `Err`. Scalar helpers and domain conversions resolve in their ordinary contexts. See [private parameters](#s-outcome-005), [public copyable inputs](#s-outcome-006), [inference](#s-infer-002) and [aggregate payloads](#s-outcome-008).

Callable entries can receive synchronous `Bytes` and `Words` views, checked Core bindings and call-local half-open windows. The [selected capability](#s-library-003) determines which reads and edits are allowed. An explicit [host view](#s-library-005) uses one checked provider and requires a separate [field contract](#s-library-006) for direct access. [Private units](#s-owner-007) can forward views and duties through calls and continuations. Native ownership transfer requires separate host admission.

The [call planner](#s-build-006) can share reachable functions across callers. `--calls shared` emits each reachable helper once. The inline and automatic strategies can also select shared calls. Each strategy preserves the entry contract. See [compilation limits](#vc-019) for host resources and execution fuel.

The [test plan](../TESTING.md) compares independently specified expectations with Core Reference and native results. The [standalone](../../docs/spec/results/surface-scalar.json), [direct export](../../docs/spec/results/surface-exports.json), [named outcome](../../docs/spec/results/surface-structured.json), [Result](../tests/results/README.md), [borrowed byte](../tests/libraries/borrowed-bytes/admission/NORMAL-TOOLS.md) and [host ordering](../tests/host-ordering/README.md) records identify the individual sources and tool revisions. See [qualification notes](#qualification-notes) for the scope of those observations.

## Source text and grammar

<a id="s-lex-001"></a>
**S-LEX-001 - Tokens.** Source MUST be valid UTF-8. S0 identifiers use ASCII letters or underscore followed by ASCII letters, digits or underscore. Case is significant. In a braced module, whitespace separates tokens and braces delimit blocks. The separate indented procedure grammar uses line breaks and indentation to delimit statements and bodies. `//` comments end at newline. `/*` comments end at the next `*/` and do not nest. Comments and string contents do not contribute keywords. The lexer chooses the longest token.

A hexadecimal prefix needs a digit after `0x`, and a separator needs a digit after the underscore. At end of input `0xa_` yields `0xa`, `_` and the end marker at column 5. Adding one space moves the end marker to column 6. [Lexer regression](../../core/tests/unit/SurfaceInference.lean) · [Token span proof](../../proofs/lean/ViveProofs/Grammar/Lexer/Spans.lean)

`INT` is a decimal integer or `0x` hexadecimal integer; underscores may occur only between digits. A leading minus is a separate operator. `FLOAT` contains a decimal point with digits on both sides, or an exponent `e`/`E` with optional sign and digits. Both lexers consume the complete decimal literal, including the exponent. Two consecutive dots start a range. `STRING` uses double quotes, valid Unicode scalars and escapes `\\`, `\"`, `\n`, `\r`, `\t`, `\0`, `\u{hex}`. Invalid escapes, surrogates and values above `0x10FFFF` are errors. There is no implicit Unicode normalization.

`BYTE-STRING` is a double-quoted physical byte operand. Raw Unicode scalars contribute their UTF-8 bytes. The short escapes are `\\`, `\"`, `\n`, `\r`, `\t` and `\0`. The escape `\xHH` consumes exactly two hexadecimal digits and emits one byte, so `"\xff"` contains the single byte 255. A raw line feed is invalid. Unicode scalar escapes of the form `\u{hex}` belong to the `STRING` token. Family constants, membership sets and physical byte-match arms use the byte spelling. [Core operands](../../core/spec/SPEC.md#quoted-byte-arguments) · [Decoder proof](../../proofs/lean/ViveProofs/Grammar/ByteLiterals.lean)

In the value grammar, `IDENT` excludes exactly the spellings in `reserved-word`, including `view`, `true` and `false`. Other quoted words can serve as identifiers outside the productions that give them a special meaning. At the start of a declaration, `sum` followed by a type name introduces a sum type. A function, local or field named `sum` leaves the interpretation of record declarations unchanged. The function `safe` takes a parameter named `fail` and binds a local named `checked` in the [match example](examples/match-result-inference.vive). Library and built-in type names follow ordinary name resolution.

Physical and logical procedures use `CORE-NAME` for places. A frame expression can read a reserved spelling when it names a place in scope. In the parameter `edit edit` of [`resize_clone_seed`](../../core/std/sequence_resize.vive), the first `edit` sets the access mode and the second names the place read by `edit.remaining`. The [Lean specification](../../proofs/lean/README.md) checks the reserved words against the parser and characterizes this scope rule.

Logical field selectors and fresh method destinations use place names.
For example, `page.view` reads a field and `if try page.read(value: view)`
can introduce `view` in the caller. At the start of an expression,
an unbound `true` or `false` is still a Boolean literal.
[Field and destination names](../../core/tests/integration/source_forms/logical_calls/places.py)

`C-BASE` is an unquoted ASCII C identifier excluding C11 keywords, or one of `char`, `void`, `short`, `int`, `long`, `unsigned`, `signed`, `float` and `double`. It names the type pointed to by a C argument.

In a braced module, semicolons terminate simple statements and the indicated declarations. There is no automatic insertion, implicit line continuation rule or silent spelling correction. Braces delimit blocks.

### Read the grammar

Start at `program` and choose `value-program`, `frame-module` or `logical-program` for the source form you’re reading. See [precedence](#s-expr-001) for the grouping and evaluation order of expressions.

The EBNF uses quoted terminals, comma for concatenation, `|` for alternatives, `[ ]` for optional terms and `{ }` for repetition. Parentheses group grammar expressions. Uppercase lexical classes are defined above. This grammar is also maintained as [grammar.ebnf](grammar.ebnf).

<!-- grammar:start -->
```ebnf
(* Surface S0. See the profile rules for admission and operation semantics. *)
program = value-program | frame-module | logical-program ;
reserved-word = "module" | "import" | "pub" | "domain" | "resource" | "type"
              | "record" | "interface" | "impl" | "const" | "view" | "edit" | "take"
              | "using" | "return" | "if" | "else" | "while" | "for" | "parallel" | "in"
              | "match" | "scope" | "break" | "continue" | "unsafe" | "spawn" | "await"
              | "true" | "false" ;
logical-program = logical-declaration, { logical-declaration } ;
(* Private ambient primitives and formulas use a precision-qualified
   operation. Only native_expr accepts a group of results. *)
ambient-name = CORE-NAME | family-name ;
ambient-declaration = "private", "ambient", ambient-name, ( "f32" | "f64" ), ".", ambient-operation, NEWLINE ;
ambient-operation = ambient-name | ( "expr" | "call_expr" ), ambient-expression
                  | "region_expr", [ "ordered" ], ambient-expression
                  | "native_expr", ( ambient-expression | "[", ambient-expressions, "]" ) ;
ambient-expressions = ambient-expression, { ",", ambient-expression } ;
ambient-expression = ambient-term, { ambient-operator, ambient-term } ;
ambient-bits = INT | "(", ambient-bits, ")" ;
ambient-term = { "!" | "-" }, ( FLOAT | "bits", "(", ambient-bits, ")" | "(", ambient-expression, ")"
             | ambient-name, [ "(", ambient-expressions, ")" ] ) ;
ambient-operator = "+" | "-" | "*" | "/" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||" ;
local-names = ( "types" | "calls" ), path, ":", ( IDENT, { IDENT } | "*" ), NEWLINE
            | "private", "type", IDENT, "=", path, NEWLINE ;
logical-declaration = local-names | ambient-declaration | logical-type-decl | code-declaration | numeric-table | code-default | column-default | static-code-declaration | "import", ( "proc", CORE-NAME | frame-word ), NEWLINE
                    | [ "pub" ], "imports", frame-word, { frame-word }, NEWLINE
                    | "pub", "import", frame-word, NEWLINE
                    | "namespace", [ CORE-NAME ], NEWLINE
                    | "namespace", CORE-NAME, "for", CORE-NAME, NEWLINE
                    | "namespace", "types", IDENT, NEWLINE
                    | fragment-header, NEWLINE,
                      INDENT, ( logical-statements | projected-rows | generated-rows ), DEDENT
                    | family-member
                    | "pub", "signature", place-name, procedure-inputs, NEWLINE
                    | literal-table
                    | family-header, NEWLINE,
                      INDENT, family-declaration, { family-declaration }, DEDENT
                    | family-instance, NEWLINE
                    | static-header, NEWLINE, INDENT, template-declaration, { template-declaration }, DEDENT ;
(* The precision in a static template can name a parameter. Its expansion
   must yield f32 or f64 in the ambient declaration. *)
(* A logical declaration can itself be a family instance or another static header with its body. *)
template-declaration = logical-declaration | "private", "ambient", ambient-name, ambient-name, ".", ambient-operation, NEWLINE
                     | provider-binding, ( "effect" | "nowait" ), template-effect-name, effect-target, [ ":", CORE-NAME ], NEWLINE
                     | static-binding, NEWLINE
                     | "static", "if", logical-value, NEWLINE, INDENT, template-declaration, { template-declaration }, DEDENT,
                       [ "static", "else", NEWLINE, INDENT, template-declaration, { template-declaration }, DEDENT ] ;
(* Each name takes the next integer starting from zero unless the author
   assigns Name = value on the same row. A column schema introduces
   one name and its attributes per row. "end" occupies its own line. *)
code-declaration = "codes", code-name, [ "c", [ code-name ] ], [ "lookup", code-name, [ "by", code-name ] ],
                   ( code-layout | "=", code-member, { code-member }, NEWLINE | NEWLINE, ( code-rows | code-attributes ), "end", NEWLINE ) ;
static-code-declaration = "static", "codes", code-name, [ "c", [ code-name ] ],
                          [ "lookup", code-name, [ "by", code-name ] ], ( projected-layout | NEWLINE,
                          INDENT, [ "columns", projected-columns ],
                          [ "order", "by", "name", NEWLINE ], projected-rows, DEDENT, "end", NEWLINE ) ;
(* A catalog on the next row ends at dedent. An equals sign
   introduces names. A column list introduces row attributes. *)
code-layout = "=", NEWLINE, INDENT, code-rows, DEDENT
            | "columns", column-line, INDENT, code-entries, DEDENT ;
projected-layout = ( "=", NEWLINE | "columns", column-line ), INDENT,
                   [ "order", "by", "name", NEWLINE ], projected-rows, DEDENT ;
projected-columns = column-line | NEWLINE, INDENT, column-line, { column-line }, DEDENT ;
column-line = code-column, { code-column }, NEWLINE ;
projected-rows = projected-row, { projected-row } ;
projected-name = ( code-name | family-name ), [ "=", ( INT | code-name | family-name ) ] ;
projected-row = ( projected-name | "(", projected-name, { projected-name }, ")" ), { [ code-name, ":" ], ( code-attribute | family-symbol | projected-bytes ) }, NEWLINE
              | catalog-call
              | static-binding, NEWLINE
              | "static", "if", logical-value, NEWLINE, INDENT, projected-rows, DEDENT,
                [ "static", "else", NEWLINE, INDENT, projected-rows, DEDENT ]
              | "static", "for", family-parameters, "in", ( code-name | family-name | family-rows ),
                NEWLINE, INDENT, projected-rows, DEDENT ;
code-rows = code-row, { code-row } ;
code-row = code-member, { code-member }, NEWLINE | INDENT, code-rows, DEDENT ;
code-member = code-name, [ "=", ( INT | scalar-member ) ] ;
code-name = IDENT | reserved-word ;
code-value = code-name, relative-code ;
relative-code = ":", ":", ( code-name | family-name ) ;
(* Relative names require a file or procedure default. Sets require one family. *)
code-number = INT | code-value | relative-code ;
(* In logical bodies, nameof(Family, expression) uses ordinary call syntax. *)
code-set = [ code-name ], ":", ":", ( "*" | "[", [ code-name, { ",", code-name } ], "]" ) ;
code-attributes = "columns", code-column, { code-column }, NEWLINE, code-entries
                | INDENT, code-attributes, DEDENT ;
column-width = "u8" | "u16" | "u32" | "u64" | "word" ;
column-family = column-width, "<", code-name, [ ".", "mask" ] ;
column-type = column-width | column-family, ">" | "f32" | "f64" | "bytes" ;
column-default = "columns", ":", { code-name, { code-name }, ":", column-type }, NEWLINE ;
(* A byte column accepts a quoted byte string or a name as literal bytes.
   Its ".." default supplies the current member name. *)
(* A type close immediately followed by a default lexes as one token. *)
code-column = code-name, [ ":", column-type ], [ "=", ( code-attribute | ".." ) ]
            | code-name, ":", column-family, ">=", ( code-attribute | ".." ) ;
(* Table indices are row numbers. A column schema selects numeric types only. *)
numeric-table = [ "private" ], "table", code-name,
                ( ( "f32" | "f64" ), NEWLINE | NEWLINE, "columns", code-column, { code-column }, NEWLINE ),
                numeric-row, { numeric-row }, "end", NEWLINE ;
numeric-row = numeric-cell, { numeric-cell }, NEWLINE ;
(* A ratio occupies one floating data cell. Both operands are whole
   decimal numerals adjoining "/" and the denominator is positive. *)
ratio-cell = [ "-" ], INT, "/", INT ;
scalar-member = code-name, ".", code-name ;
numeric-cell = [ "-" ], ( INT | FLOAT ) | ratio-cell | scalar-member ;
code-entries = code-entry, { code-entry } ;
code-entry = ( code-member | code-group ), { [ code-name, ":" ], ( code-attribute | byte-parts ) }, NEWLINE | INDENT, code-entries, DEDENT ;
code-group = "(", code-member, { code-member }, ")" ;
code-attribute = code-number | code-name | scalar-member | "-", INT | [ "-" ], FLOAT | ratio-cell | BYTE-STRING ;
(* Parenthesized parts form one cell of a bytes column after substitution. *)
byte-parts = "(", byte-part, { byte-part }, ")" ;
byte-part = BYTE-STRING | ".." ;
projected-key = code-name | family-name ;
projected-piece = byte-part | family-parameter | "..", projected-key, ".", projected-key
                | projected-key, ":", ":", projected-key, ".", projected-key ;
projected-bytes = "(", projected-piece, { projected-piece }, ")" ;
family-declaration = family-member | logical-type-decl | ambient-declaration
                   | static-header, NEWLINE, INDENT, family-declaration, { family-declaration }, DEDENT
                   | static-binding, NEWLINE
                   | "static", "if", logical-value, NEWLINE, INDENT, family-declaration, { family-declaration }, DEDENT,
                     [ "static", "else", NEWLINE, INDENT, family-declaration, { family-declaration }, DEDENT ] ;
arithmetic-mode = ( "checked" | "wrapping" ), [ "ambient" ] ;
family-member = logical-procedure | logical-provider | "arithmetic", arithmetic-mode, NEWLINE
                    | "defaults", frame-word, arithmetic-mode, NEWLINE
                    | "places", ( ":", frame-word | typed-groups ), NEWLINE
                    | signature-declaration, NEWLINE ;
signature-declaration = "signature", ( [ "edit" ], ":", typed-role, { [ "," ], typed-role }
                                  | place-name, [ "cold" ], logical-signature ) ;
typed-role = typed-names | place-selection, ":", frame-word ;
typed-groups = typed-names, { [ "," ], typed-names } ;
typed-names = CORE-NAME, { CORE-NAME }, ":", frame-word ;
family-header = "family", template-head ;
literal-table = "static", "table", IDENT,
                ( NEWLINE, INDENT, literal-table-line, { literal-table-line }, DEDENT
                | "=", NEWLINE, INDENT, generated-rows, DEDENT ) ;
literal-table-line = family-lines, [ "," ], NEWLINE ;
generated-rows = generated-row, { generated-row } ;
generated-row = literal-table-line | catalog-call
              | static-binding, NEWLINE
              | "static", "if", logical-value, NEWLINE, INDENT, generated-rows, DEDENT,
                [ "static", "else", NEWLINE, INDENT, generated-rows, DEDENT ]
              | "static", "for", family-parameters, "in", ( code-name | family-name | family-rows ),
                NEWLINE, INDENT, generated-rows, DEDENT ;
(* A caller block supplies rows at the fragment's splice. *)
catalog-call = fragment-call, NEWLINE, [ INDENT, (projected-rows | generated-rows), DEDENT ] ;
static-binding = "static", ( family-parameter, ":=" | "let", family-parameter, "=" ), logical-value ;
static-header = "static", "for", family-parameters, "in", ( family-rows | code-name ) ;
fragment-header = [ "asm" ], "fragment", template-head, [ "local", fragment-local, { [ "," ], fragment-local } ] ;
fragment-local = family-parameter | ".." ;
template-head = IDENT, "(", [ template-names ], ")" | IDENT, { template-parameter } ;
template-names = template-parameter, { ",", template-parameter } ;
template-parameter = family-parameter, [ ":", IDENT | "=", template-argument ] ;
family-parameter = IDENT | "{", IDENT, "}" ;
family-names = family-parameter, { ",", family-parameter } ;
family-parameters = family-parameter, { family-parameter } | "(", family-names, ")"
                  | family-parameter, ",", family-parameter, { family-parameter } ;
family-instance = "instantiate", IDENT, template-arguments
                | "defaults", "..", IDENT, template-arguments, [ arithmetic-mode ] ;
(* The argument reader binds a name after the statement has been selected. *)
template-use = ( IDENT | family-name ), template-arguments ;
fragment-call = "expand", template-use ;
(* An unmarked template parameter accepts parenthesized text with one or
   more nonempty fragment-input groups separated by commas.
   An annotated fragment parameter captures one value expression.
   The name "expr" infers the type. Other names specify it. FRAGMENT-TOKEN
   is a located mixed token except a bracket, ";" or end of input. *)
fragment-input = fragment-part, { fragment-part } ;
fragment-part = FRAGMENT-TOKEN | "(", { fragment-part }, ")" | "[", { fragment-part }, "]"
              | "{", { fragment-part }, "}" ;
template-arguments = "(", [ template-argument, { ",", template-argument } ], ")" | { template-argument } ;
template-argument = ".." | family-constant | fragment-input | "[", [ static-family-row, { ",", static-family-row } ], "]" ;
(* Within a literal table, breaks after "[" and before "]" contribute
   NEWLINE. Other breaks between items and their tokens are whitespace.
   A declaration continues when "[" ends its opening physical line.
   With one bare binder, every unparenthesized cell is a separate row. *)
family-bound = INT | ( code-name | family-name ), [ relative-code ], { ".", ( IDENT | family-name ) }
             | BYTE-STRING, ".", IDENT | "(", logical-value, ")" ;
family-range = [ family-bound ], "..", family-bound ;
family-rows = family-range | "[", [ family-lines ], "]"
            | "[", NEWLINE, [ family-lines, [ "," ], NEWLINE ], "]" ;
family-body-rows = family-range | "[", [ NEWLINE ], [ family-lines, [ NEWLINE ] ], "]"
                 | "[", NEWLINE, family-lines, ",", NEWLINE, "]"
                 | "[", NEWLINE, "..", "body", NEWLINE, "]" ;
family-lines = static-family-row, { ",", static-family-row } ;
static-family-row = static-family-cell, { static-family-cell } | "(", static-family-cell, { ",", static-family-cell }, ")" ;
static-family-cell = family-constant | infix-op ;
(* In template bodies the pieces of an interpolated name are adjacent.
   Each braced parameter supplies its spelling before name resolution. *)
family-name = [ code-name ], "{", CORE-NAME, "}", { code-name | INT | "{", CORE-NAME, "}" } ;
family-symbol = ( code-name | family-name ), { ".", ( IDENT | family-name ) },
                ( ":", ":", ( code-name | family-name | "*" ), { ".", ( IDENT | family-name ) }
                | { "[", [ "@" ], ( code-name | code-number ), "]", { ".", ( IDENT | family-name ) } } ) ;
family-constant = family-symbol | relative-code | INT | FLOAT | BYTE-STRING ;
value-program = "module", path, ";", { import-decl }, { declaration } ;
(* Package interfaces and implementation files accept these additional declarations. *)
package-definition = "implements", IDENT, "(", [ IDENT, { ",", IDENT } ], ")", block ;
package-signature = [ "pub" ], IDENT, "(", [ arguments ], ")", "->", result-type, [ effects ], [ "exits", package-exit, ",", package-exit ], ";" ;
package-exit = ( "ok" | "err" ), [ "(", [ IDENT, { ",", IDENT } ], ")" ], "=", IDENT, [ "(", [ IDENT, { ",", IDENT } ], ")" ] ;
import-decl = "import", ( path | STRING ), [ "as", IDENT ], ";" ;
declaration = braced-declaration | projection-group | [ "pub" ], ( domain-decl | alias-decl | record-decl | sum-decl | resource-decl | function | forwarding-decl | operation-body-decl | lexical-operation-decl | constant | interface-decl | implementation ) ;
projection-group = "core", "{", IDENT, { ",", IDENT }, "}", "->", type, ";" ;
domain-decl = "domain", IDENT, "=", ( declaration-integer, [ "..", declaration-integer ] | "word" | integer-type ), ";" ;
declaration-integer = signed-integer | ( "word" | integer-type ), ".", ( "min" | "max" ) ;
alias-decl = "type", IDENT, [ parameters ], "=", type, ";" ;
signed-integer = [ "-" ], INT ;
record-decl = "record", IDENT, [ parameters ], "{", { field }, "}" ;
resource-decl = "resource", IDENT, [ parameters ], [ "using", IDENT ], ";" ;
field = [ "pub" ], IDENT, { IDENT }, ":", type, ";" ;
sum-decl = "sum", IDENT, [ parameters ], "{", variant, { ",", variant }, [ "," ], "}" ;
variant = IDENT, [ "(", type, { ",", type }, ")" ] ;
parameters = "[", parameter-type, { ",", parameter-type }, "]" ;
parameter-type = IDENT, [ ":", type, { "+", type } ] ;
type = "host", path | path, [ "[", type, { ",", type }, "]" ] | "(", [ type, { ",", type } ], ")" ;
result-type = type | variant, "|", variant, { "|", variant } ;
function = IDENT, [ parameters ], "(", [ arguments ], ")", [ "->", result-type ], [ effects ], ( block | expression-body | ";" | core-binding ) ;
expression-body = "=>", ( expression, ";" | matched-result ) ;
core-binding = "=", IDENT, [ "[", IDENT, { ",", IDENT }, "]" ], ";" ;
forwarding-decl = IDENT, "=", IDENT, ".", IDENT, "(", [ literal-binding, { ",", literal-binding } ], ")", ";" ;
literal-binding = IDENT, ":", forwarding-literal ;
forwarding-literal = INT | "true" | "false" | "(", forwarding-literal, ")" ;
operation-body-decl = IDENT, "=", "core", ".", IDENT, "(", [ word-binding, { ",", word-binding } ], ")", ( operation-body, [ "else", operation-body ] | "else", operation-body ) ;
word-binding = IDENT, ":", INT ;
operation-body = "{", { operation-action }, ( operation-return | operation-call ), "}" ;
operation-return = "return", "(", [ operation-result, { ",", operation-result } ], ")", ";" ;
operation-result = IDENT, [ ":", ( INT | IDENT ) ] ;
operation-call = [ "core", "." ], IDENT, "(", [ role-binding, { ",", role-binding } ], ")",
                 ( "both", operation-body | operation-body, "else", operation-body ) ;
role-binding = IDENT, ":", IDENT ;
lexical-operation-decl = IDENT, "(", [ incoming-role, { ",", incoming-role } ], ")", "=", "core", ".", IDENT,
                         "(", [ word-binding, { ",", word-binding } ], ")", lexical-body, "else", lexical-body ;
incoming-role = IDENT, ":", IDENT, ".", IDENT, "(", IDENT, ")" ;
lexical-body = "{", ( lexical-call, lexical-body, "else", lexical-body | "return", lexical-call, ";"
                     | "return", ( "ok" | "err" ), "(", [ IDENT, { ",", IDENT } ], ")", ";" ), "}" ;
lexical-call = [ "core", "." ], IDENT, "(", [ role-binding, { ",", role-binding } ], ")" ;
operation-action = IDENT, ":=", INT, ";" | "drop", "(", IDENT, ")", ";"
                 | "exchange", "(", IDENT, ",", INT, ",", IDENT, ")", "else", "{", "}" ;
arguments = argument, { ",", argument } ;
argument = [ mode ], IDENT, { IDENT }, [ ":", type, [ "@", IDENT ] ] ;
mode = "view" | "edit" | "take" ;
effects = "!", "{", [ effect, { ",", effect } ], "}" ;
effect = path | "spawn" | "unsafe" ;
constant = "const", IDENT, ":", type, "=", expression, ";" ;
interface-decl = "interface", IDENT, [ parameters ], "{", { function }, "}" ;
implementation = "impl", type, "for", type, "{", { function }, "}" ;
block = "{", { statement }, "}" ;
statement = host-capture | failure-binding | outcome-binding | record-binding | binding | assignment | return | conditional | loop | count-iteration | iteration | match | scope
          | "break", ";" | "continue", ";" | "unsafe", block | expression, ";" ;
outcome-binding = IDENT, [ "(", pattern-binding, { ",", pattern-binding }, ")" ], ":=", expression, "else", branch-body ;
record-binding = "(", pattern-binding, ",", [ pattern-binding, { ",", pattern-binding }, [ "," ] ], ")", ":=", expression, ";" ;
failure-binding = "using", ( "keep" | "replace" ), IDENT, ":=", expression, ";" ;
binding = [ "using" ], IDENT, [ ":", type ], ":=", expression, ";" ;
host-capture = "view", IDENT, ":=", expression, ";" ;
assignment = place, "=", expression, ";"
           | IDENT, [ ".", IDENT ], numeric-op, "=", expression, ";"
           | IDENT, [ ".", IDENT ], unit-op, ";" ;
(* The two signs of an increment or decrement must be adjacent. *)
unit-op = "+", "+" | "-", "-" ;
place = IDENT, { ".", IDENT | "[", expression, "]" } ;
return = "return", [ expression ], ";" | returned-match ;
returned-match = "return", matched-result ;
matched-result = "match", expression, "{", returned-arm, { returned-arm }, "}", ";" ;
returned-arm = pattern, "=>", expression, ";" ;
match-value = "match", expression, "{", match-value-arm, { match-value-arm }, "}" ;
match-value-arm = IDENT, [ "(", pattern-binding, { ",", pattern-binding }, ")" ], "=>", expression, ";" ;
branch-body = block | return ;
conditional = "if", expression, branch-body, [ "else", ( branch-body | conditional ) ] ;
loop = "while", expression, block ;
count-iteration = "for", IDENT, "in", [ "0" ], "..", expression, block ;
iteration = [ "parallel" ], "for", [ mode ], IDENT, [ ",", IDENT ], "in", expression, block ;
match = "match", expression, "{", arm, { arm }, "}" ;
arm = pattern, "=>", branch-body ;
pattern = "_" | INT | "true" | "false" | path, [ "(", pattern-binding, { ",", pattern-binding }, ")" ] ;
pattern-binding = IDENT | "_" ;
scope = "scope", IDENT, block ;
expression = prefix, { binary-op, prefix | "in", ( membership-set | prefix, ( ".." | "..=" ), prefix ) } ;
expression-list = expression, { ",", expression } ;
membership-set = BYTE-STRING | "[", [ INT, { ",", INT } ], "]" ;
prefix = { prefix-op }, postfix ;
prefix-op = "!" | "-" | "~" | "await" | "move" | "edit" | "&" ;
postfix = primary, { "(", [ call-arguments ], ")" | ".", IDENT | "[", expression, "]" | "?" } ;
call-arguments = call-argument, { ",", call-argument } ;
call-argument = [ IDENT, ":" ], expression | argument-range (* logical calls only *) ;
atom = INT | FLOAT | "true" | "false" | "spawn", IDENT, block | match-value ;
primary = atom | STRING | path | "if", expression, "then", expression, "else", expression
        | "(", [ expression-list ], ")" | "[", [ expression-list ], "]" ;
binary-op = infix-op | ".." ;
infix-op = "||" | "&&" | "==" | "!=" | "<" | "<=" | ">" | ">=" | numeric-op ;
numeric-op = "+" | "-" | "*" | "+%" | "-%" | "*%" | "/" | "%" | "<<" | ">>" | "<<%" | ">>%" | "&" | "^" | "|" ;
path = IDENT, { ".", IDENT } ;
(* IDENT, INT, FLOAT, STRING and BYTE-STRING are lexical classes defined by S-LEX-001. *)


(* S-FRAME-001. CORE-NAME is a physical symbol. Backticks quote one symbol.
   Core interprets the assembled operands, including type arguments, windows,
   frame groups and grants, according to the receiving declaration or opcode. *)
frame-module = "frame", "module", path, ";", { frame-declaration } ;
frame-declaration = braced-declaration | [ "private" | "policy" ], ( frame-procedure | frame-import | frame-directive ) ;
frame-import = "import", ( STRING | frame-word ), [ "as", CORE-NAME ], ";" ;
frame-procedure = "proc", frame-word, [ "cold" ], "(", [ frame-formal, { ",", frame-formal } ], ")",
                  "ok", frame-arguments, "err", frame-arguments, frame-block ;
frame-formal = [ "val" | "read" | "edit" ], ( frame-word | frame-slot, { frame-slot }, ":", frame-word ) ;
frame-slot = CORE-NAME, [ "?" ] ;
frame-directive = frame-word, frame-arguments, ( ";" | "{", { frame-word, frame-arguments, ";" }, "}" )
                | "codes", frame-arguments, "{", { ( frame-word | "(", code-name, { code-name }, ")" ), frame-arguments, ";" }, "}" ;
frame-arguments = "(", [ frame-argument, { ",", frame-argument } ], ")" ;
(* In a logical procedure, name trailing operands in declaration order
   or override positions immediately after a forwarded range.
   A skipped input needs a declared default or a forwarded place. *)
frame-argument = [ place-path, ":" ], ( frame-operand | logical-value )
               | "..", [ place-path, [ ".." ] ] | "group", frame-arguments ;
frame-operand = [ "edit" | "move" | "take" | "&" ], frame-word
              | [ "edit" ], frame-word, "[", frame-window, "]"
              | [ "edit" | "&" ], frame-word, "[", logical-value, "]", { ".", CORE-NAME } ;
(* The three physical operands src, =>, dst form a single actual.
   The success edge writes the staged word to dst. *)
policy-arguments = "(", [ policy-actual, { ",", policy-actual } ], ")" ;
policy-actual = frame-argument | frame-word, ",", "=>", ",", CORE-NAME ;
frame-call = frame-word, frame-arguments | call-policy, frame-word, policy-arguments ;
frame-word = frame-part, { frame-part } | [ plain-frame-word ], "=", [ frame-word ] ;
plain-frame-word = frame-part, { frame-part } ;
frame-part = CORE-NAME | family-name | computed-word | INT | BYTE-STRING | FLOAT | ":" | "." | "?" | "@" | "%" | "|" | "-"
           | "->" | "+" | "*" | "/" | "<<" | ">>" | ".." | "&"
           | frame-type-arguments
           | "[", "]" | "[", frame-word, { ",", frame-word }, "]" | "[", frame-window, "]" ;
frame-type-arguments = "<", frame-word, { ",", frame-word }, ">" ;
frame-block = "{", { frame-statement }, "}" ;
frame-statement = logical-statement | frame-exit | frame-conditional | frame-guard | "while", logical-value, frame-block
                | "goto", CORE-NAME, ";" | CORE-NAME, ":" | frame-block
                | CORE-NAME, ":=", logical-value, ";" | frame-operation ;
frame-guard = "guard", logical-values, [ "else", CORE-NAME | "->", CORE-NAME, ",", CORE-NAME ], ";" ;
(* After "private" alone the name begins with an identifier outside the declaration keywords. *)
logical-introducer = [ "private" | "policy" ], "fn" | "private" ;
logical-procedure = ( logical-introducer | "pub", "fn" ), frame-word, [ "cold" ], [ "open", "in", frame-word ], [ progress ],
                    [ "[", arithmetic-mode, "]" ],
                    ( ( logical-signature | logical-frame-states | ":", CORE-NAME ),
                      ( "=", logical-body-results, NEWLINE | logical-body )
                    | ( logical-signature | ":", CORE-NAME ), "=>", logical-body-results, NEWLINE
                    | [ procedure-inputs ], "=>", ( logical-value, NEWLINE | logical-body ) ) ;
assignment-destination = destination-names | frame-place, { ",", frame-place } ;
assignment-rule = ( "_" | logical-condition ), "=>", logical-results ;
assignment-head = assignment-destination, "=" | frame-place, ( numeric-op | "." ), "=" ;
ordered-assignment = assignment-head, ( assignment-rule, NEWLINE
                   | NEWLINE, INDENT, assignment-rule, NEWLINE, { assignment-rule, NEWLINE }, DEDENT ) ;
braced-assignment = assignment-head, ( assignment-rule, ";"
                  | "{", assignment-rule, ";", { assignment-rule, ";" }, "}" ) ;
(* Only the last row may supply the unconditional '_' fallback. *)
conditional-rule = logical-condition, "=>", logical-results ;
(* A final tuple begins with an expression and a comma at the outermost
   indentation of a declaration with several named results. A final
   single value belongs to an anonymous single-result declaration,
   at the first statement's indentation. A call resolved to one
   value may supply the result. A complete frame call, explicit
   policy or outcome edge selects a statement. *)
(* In the token stream of a logical body, a physical line break inside
   open parentheses is whitespace. The next NEWLINE occurs at depth zero. *)
logical-body = NEWLINE, INDENT, [ code-default ], logical-statements, DEDENT ;
code-default = "codes", ":", ( code-imports, [ [ "," ], "*", code-imports ] | "*", code-imports ), NEWLINE ;
code-imports = code-import, { [ "," ], code-import } ;
code-import = code-name, [ ":", ":", "*" ] ;
(* A typed header precedes the Core target sections and their closing end. *)
assembly-header = "private", "asm", "fn", ( CORE-NAME | family-name ),
                  ( logical-signature | ":", CORE-NAME ) ;
logical-provider = provider-binding, [ provider-effect ], NEWLINE | region-binding, NEWLINE ;
region-binding = [ "pub" ], "extern", "region", frame-word, logical-signature,
                 "=", ( CORE-NAME, [ CORE-NAME ] | ( "edit" | "initialize" ), "via", frame-word ) ;
provider-binding = [ "pub" ], "extern", "c", [ provider-mode ], frame-word,
                   ( logical-signature | ":", CORE-NAME ), "=", provider-target ;
(* A complete type, selection, splice or default ends an input group.
   Inside parentheses, use a comma before &role or to end an untyped group. *)
input-defaults = default-group, { [ "," ], default-group } ;
default-group = [ "val" ], CORE-NAME, { CORE-NAME }, [ ":", frame-word ], "=", declaration-integer ;
input-list = named-input, { [ "," ], named-input }, [ [ "," ], input-defaults ] | input-defaults ;
parenthesized-inputs = "(", [ input-list ], ")" ;
procedure-inputs = parenthesized-inputs | input-list ;
logical-signature = procedure-inputs, [ logical-exits ] | logical-exits
                  | parenthesized-inputs, ":", frame-word, [ logical-refusal ] ;
(* A single bare name denotes a declared place first, then a builtin
   or capitalized type, otherwise a named output. A dotted path names
   an exact input group member or a type. A leading colon forces a type. *)
logical-exits = "->", ( logical-result-type | named-outputs ), [ logical-refusal ]
              | logical-refusal ;
logical-result-type = ":", frame-word
                    | [ "&" ], ( place-path | family-name ), [ frame-type-arguments ],
                      { "[", [ dimension ], "]" }, [ "@", place-path, ( "&", place-path | { "|", place-path } ) ] ;
named-outputs = logical-output, { [ "," ], logical-output }
              | required-output, { required-output }, logical-output, "=", declaration-integer ;
required-output = logical-output, "," | output-names, ":", plain-frame-word ;
logical-output = output-names, [ ":", plain-frame-word ] ;
output-names = [ "?" ], place-path, { place-path } ;
logical-refusal = "!", logical-error, { [ "," ], logical-error } ;
logical-mode = "view" | "edit" | "take" | "val" ;
logical-input = logical-group | "&", CORE-NAME | [ logical-mode ], opened-input ;
opened-input = place-selection, [ ":", frame-word ] ;
selected-place = CORE-NAME, place-selector ;
place-selector = "(", ( ".." | CORE-NAME, { CORE-NAME } ), ")" ;
opened-place = "..", CORE-NAME | selected-place ;
named-input = logical-input | [ logical-mode ], "..", CORE-NAME
            | "..", CORE-NAME, ":", CORE-NAME ;
logical-error = place-path, { place-path }, [ ":", frame-word ] ;
logical-frame-states = "(", frame-states, ")", [ "->", frame-states ], [ "!", frame-states ] ;
frame-states = frame-state, { ",", frame-state } ;
frame-state = "%", CORE-NAME, [ ".", CORE-NAME ] ;
logical-group = [ logical-mode | "?" ], CORE-NAME, { CORE-NAME }, [ ":", frame-word ] ;
logical-statements = { logical-line | logical-control } ;
(* Packed stores resolve the width (u16, u24, u32, u48 or u64) after
   family substitution. The order, index and value are expressions. *)
frame-index-store = ( CORE-NAME | family-name ), ".", ( CORE-NAME | family-name ), [ "(", logical-value, ")" ],
                    "[", frame-index, "]", [ "?" ], "=", logical-value ;
(* A name declared in a place procedure, such as view, can appear at any
   depth of its expressions. Resolution checks the name in its scope. *)
frame-assignment = frame-index-store | frame-place, "=", logical-values | destination-names, "=", logical-results
                 | place-path, ",", place-path, { ",", place-path }, "=", logical-results ;
(* Each name is a separate operand. An initial statement keyword keeps its
   usual meaning. A comma after it introduces the explicit tuple form. *)
destination-names = CORE-NAME, { CORE-NAME } ;
(* A space-delimited call starts with a named operation. Its operands
   begin with a symbol, borrow, literal or forwarded range. Their parts are adjacent. *)
logical-operation = ( CORE-NAME | family-name ), { ( "." | "-" ), ( CORE-NAME | family-name ) | frame-type-arguments } ;
logical-operand = [ place-path, ":" ], ( [ "edit" | "move" | "&" ], ( CORE-NAME | family-name ) | relative-code | INT | FLOAT | BYTE-STRING | ".." ), { frame-part | "=" } ;
logical-update = frame-place, numeric-op, "=", logical-value ;
logical-unit-update = frame-place, unit-op ;
logical-call-update = frame-place, ".", "=", CORE-NAME, [ frame-type-arguments ], frame-arguments, [ "?" ] ;
member-writes = "set", frame-place, "(", member-write, { ",", member-write }, ")", [ "?" ] ;
member-write = CORE-NAME, [ ":", logical-value ] ;
frame-window = [ logical-value ], "..", [ logical-value ] | logical-value, ",", logical-value ;
(* A leading "@" requires a scalar byte layout. The expression counts bytes. *)
frame-index = [ "@" ], logical-value ;
(* In logical bodies, the braces start with an adjacent opening parenthesis.
   Use integer arithmetic and the lengths of selected code families. *)
computed-word = [ IDENT ], "{", "(", logical-value, ")", { binary-op, frame-prefix }, "}" ;
frame-place = ( CORE-NAME | family-name | computed-word ), { ".", CORE-NAME | "[", ( frame-window | frame-index ), "]" } ;
logical-values = logical-value, { ",", logical-value } ;
(* A logical assignment, binding, return or fail can also supply
   one positional group between commas or up to the end of the statement. *)
logical-result = logical-value | "..", ( field-literal | place-path ) | result-group ;
logical-results = logical-result, { ",", logical-result } ;
logical-body-results = logical-results | "if", logical-condition, "then", logical-results, "else", logical-results ;
(* A bare identifier here must resolve to an opened code member. *)
logical-set-member = code-number | IDENT | "-", INT ;
(* A flat list uses a gap between each pair of cells on the same row. *)
plain-set-member = INT | IDENT | "-", INT ;
plain-set = "[", plain-set-member, plain-set-member, { plain-set-member }, "]"
          | [ code-name ], ":", ":", "[", code-name, code-name, { code-name }, "]" ;
logical-membership-set = code-set | plain-set | BYTE-STRING | "[", [ logical-set-member, { ",", logical-set-member } ], "]" ;
(* A braced operator in a template must expand to a single infix-op. *)
logical-value = frame-prefix, { ( binary-op | "{", CORE-NAME, "}" ), frame-prefix | "in", ( logical-membership-set | logical-bound, ( ".." | "..=" ), logical-bound ) } ;
logical-bound = frame-prefix, { numeric-op, frame-prefix } ;
frame-prefix = { prefix-op }, frame-primary,
               { [ frame-type-arguments ], "(", [ frame-value-arguments ], ")" | ".", CORE-NAME | "[", ( frame-window | frame-index ), "]" | "?" } ;
frame-value-arguments = static-elements | frame-value-argument, { ",", frame-value-argument } ;
(* In a logical body, gaps delimit simple operands between commas.
   A range keeps its source: ".. value" reads the same way as "..value".
   A bare range may end a group or precede a labelled atom. A mode
   change or compound operand still uses a comma. *)
(* A finite operand column has at least two cells on one row,
   with a gap before each successive head. *)
finite-name = CORE-NAME, { ".", CORE-NAME } ;
finite-cell = INT | finite-name ;
finite-column = "[", finite-cell, finite-cell, { finite-cell }, "]" ;
column-test = ( "all" | "any" ), finite-column, [ ".", finite-name, [ "(", ")", [ "?" ] ] ],
              [ ( "==" | "!=" | "<" | "<=" | ">" | ">=" ), ( code-number | signed-integer | finite-name ) ] ;
positional-cell = family-constant, { ".", ( IDENT | family-name ) } ;
result-cell = positional-cell | "..", ( field-literal | place-path ) ;
result-group = result-cell, result-cell, { result-cell } ;
argument-cell = [ place-path, ":" ], positional-cell | argument-range ;
argument-group = argument-cell, argument-cell, { argument-cell } ;
(* Named operands occur in declaration order. With a range they immediately
   follow it. Without one they form a suffix in a logical call or constructor. *)
frame-value-argument = [ place-path, ":" ], logical-value | argument-range
                     | ( "edit" | "move" ), frame-place, { frame-place }
                     | argument-group ;
argument-range = "..", [ field-literal | place-path, [ ".." ] ] ;
field-literal = [ "-" ], ( INT | FLOAT ) | "true" | "false" ;
(* In the single right-hand expression of a multiple assignment or
   binding, a spaced column supplies one cell per destination. *)
tuple-column = "each", finite-column ;
(* A template supplies every positional operand of a call or constructor,
   or every element of a fixed array or byte table, on one physical line. *)
static-elements = "static", "for", family-parameters, "in",
                  ( family-rows | code-name | family-name ), "=>", logical-value ;
frame-primary = "[", static-elements, "]"
              | tuple-column | column-test | family-name | [ [ code-name ], ":", ":" ], computed-word | atom | code-value | relative-code | BYTE-STRING | CORE-NAME | "..", "0" | "if", logical-value, "then", logical-value, "else", logical-value
              | ".", "(", [ frame-value-arguments ], ")"
              | "(", [ logical-values ], ")" | "[", { logical-value, [ "," ] }, "]" ;
logical-field-offset = "edit", CORE-NAME | logical-value ;
logical-field-group = CORE-NAME, "(", logical-values, ")" ;
logical-place-call = [ call-policy ], logical-operation, logical-operand, { logical-operand } ;
(* In a logical statement, only a visible literal fragment without an
   ordinary binding can use this form. Without parentheses, separate
   the first input from the name. A bracketed first input then needs
   another input on the same row and an indented body. *)
direct-fragment-call = IDENT, "(", [ template-argument, { ",", template-argument } ], ")"
                     | IDENT, (fragment-start | "[", [ family-lines ], "]", [ "," ], (fragment-start | frame-value-argument)), { [ "," ], ( frame-value-argument | fragment-start | family-rows ) } ;
fragment-start = family-constant | "&", family-symbol | argument-range ;
logical-condition = logical-value | [ "!" ], "try", ( frame-call | parallel-call | logical-place-call ) ;
logical-binding = destination-names, ":", plain-frame-word, ":=", logical-value
                | ( destination-names | CORE-NAME, ",", CORE-NAME, { ",", CORE-NAME } ), ":=", logical-results ;
logical-chain = CORE-NAME, "=", CORE-NAME, "=", { CORE-NAME, "=" }, logical-value ;
logical-using = "using", [ "on", "fail" ], CORE-NAME, [ [ ":", plain-frame-word ], ( ":=" | "=" ), logical-value ] ;
logical-cleanup = ( "drop" | "clear" ), CORE-NAME, { ",", CORE-NAME } | logical-using ;
static-bytes = "static", "bytes", CORE-NAME, [ "as", CORE-NAME ] ;
(* One initializer supplies the same value to every name in its group. *)
logical-local = ( CORE-NAME | family-name ), [ "?" ], { CORE-NAME }, [ ":", frame-word ], [ "=", logical-value ] ;
logical-locals = "let", ( "..", CORE-NAME | logical-local, { ",", logical-local } )
               | "view", CORE-NAME, [ ":", frame-word ], ":=", logical-value ;
(* A complete statement after then occupies a branch-local block. *)
logical-inline = [ "else" ], "if", logical-condition, "then", logical-line ;
logical-alternate = "else", logical-line ;
logical-line = ( conditional-rule | logical-locals | parallel-call, [ frame-successors | "either" ] | logical-place-call, [ frame-successors ]
                 | "..", "body" (* once inside a statement fragment *)
                 | fragment-call | direct-fragment-call | lexical-expression
                 | ( "read" | "write" ), CORE-NAME, "[", logical-field-offset, "]", logical-field-group, { logical-field-group }
                 | frame-assignment, [ "or", "return", [ logical-results ] ]
                 | logical-chain
                 | logical-binding | opened-place, ":=", logical-values
                 | logical-places | logical-update | logical-unit-update | logical-call-update | member-writes
                 | ( logical-operation, frame-arguments | call-policy, logical-operation, policy-arguments ), [ frame-successors | "either" | "or", "retry" ]
                 | "guard", logical-values, [ frame-successors ]
                 | "if", logical-condition, ( ( "return" | "fail" ), [ logical-results ] | "break" | "continue" | "goto", CORE-NAME )
                 | "return", [ logical-results ] | "fail", [ logical-results ]
                 | logical-value, ",", logical-results
                 | "on", "fail", ( "return", [ logical-results ] | "goto", CORE-NAME | frame-word, frame-arguments, [ "either" ] )
                 | logical-cleanup
                 | static-binding
                 | static-bytes
                 | "until", logical-condition | "goto", CORE-NAME | CORE-NAME, ":" | logical-value ), NEWLINE ;
logical-control = ordered-assignment | logical-inline | logical-alternate | ( fragment-call | direct-fragment-call | lexical-head | scoped-function, lexical-value-body
                    | indexed-edit | region-edit | logical-using | "on", "fail" | "with", "ambient" | logical-opening
                    | "retry" | "repeat", [ logical-value ] | "if", logical-condition | "else", [ "if", logical-condition ] | "while", logical-condition
                    | logical-iteration
                    | "static", ( "for" | "expand" ), family-parameters, "in", ( family-body-rows | code-name ) ),
                  NEWLINE, INDENT, logical-statements, DEDENT
                | "static", "if", logical-value, NEWLINE, INDENT, logical-statements, DEDENT,
                  [ "static", "else", NEWLINE, INDENT, logical-statements, DEDENT ]
                | "match", logical-value, [ "as", code-name ], NEWLINE, INDENT, logical-arm, { logical-arm }, DEDENT ;
logical-iteration = logical-traversal, [ "where", logical-condition ] ;
logical-traversal = "for", CORE-NAME, "in", logical-interval
                  | "for", [ CORE-NAME, "," ], logical-item, "in", logical-value, [ "over", logical-interval ]
                  | "for", [ CORE-NAME, "," ], logical-item, logical-item, { logical-item }, "in",
                    collection-path, collection-path, { collection-path }, [ "over", logical-interval ] ;
logical-item = "set", CORE-NAME | [ "place" ], ( CORE-NAME | opened-place ) ;
collection-path = [ "&" ], CORE-NAME, { ".", CORE-NAME } ;
logical-interval = [ logical-value ], "..", logical-value ;
logical-places = "place", place-alias, { ",", place-alias } ;
place-alias = alias-part, "=", alias-path | place-selection ;
place-selection = "..", alias-path | alias-path, place-selector | alias-path, ".", alias-part ;
(* In a procedure header the index is an INT or alias-part. *)
alias-path = alias-part, { ".", alias-part | "[", logical-value, "]" } ;
alias-part = CORE-NAME | family-name ;
indexed-edit = "edit", place-path, "[", logical-value, "]", "as", ( CORE-NAME | opened-place ),
               [ "->", named-outputs ], ( "?" | "else", CORE-NAME ) ;
region-edit = "edit", "region", "<", plain-frame-word, ">", "[", logical-value, "]", "as",
              ( CORE-NAME | opened-place ), [ "->", ( ".." | named-outputs ) ], ( "?" | "else", CORE-NAME ) ;
logical-opening = "with", ( "edit" | "move" ), place-path, [ "as", ( logical-field-bindings | logical-case-bindings ) ] ;
logical-field-bindings = CORE-NAME, { CORE-NAME } | { CORE-NAME }, "..", { CORE-NAME } ;
case-fields = CORE-NAME, { ",", CORE-NAME } | { CORE-NAME, "," }, "..", { ",", CORE-NAME } ;
logical-case-bindings = CORE-NAME, "(", [ case-fields ], ")", "?" ;
(* A bare name in a family template denotes a parameter whose actual supplies the label. *)
logical-label = code-number | CORE-NAME ;
place-bindings = "(", case-fields, ")" ;
logical-arm = ( CORE-NAME, place-bindings | logical-label, { "|", logical-label } | BYTE-STRING, { "|", BYTE-STRING } | "_" ), "=>",
              ( logical-line | logical-body-results, NEWLINE | NEWLINE, INDENT, logical-statements, DEDENT ) ;
frame-conditional = "if", logical-condition, frame-block, [ "else", ( frame-block | frame-conditional ) ] ;
frame-exit = "return", ( "ok" | "err" ), [ "(", [ frame-output, { ",", frame-output } ], ")" ], ";" ;
frame-output = [ CORE-NAME, "=" ], ( logical-value | "move", ( CORE-NAME | "(", CORE-NAME, ")" ) ) ;
frame-operation = frame-call, [ frame-successors | "either" | "or", "retry" ], ";" ;
frame-successors = "?" | "else", CORE-NAME | "->", CORE-NAME, { ",", CORE-NAME } ;

(* S-FRAME-002. Logical places, signatures and exits are shared by both
   module styles. A declaration may also name a Core operation directly. *)
integer-type = "i8" | "u8" | "i16" | "u16" | "i32" | "u32" | "i64" | "u64" ;
range-type = "range", "<", signed-integer, ",", signed-integer, [ ",", integer-type ], ">" ;
array-type = "array", "<", place-type, ",", dimension, ">" ;
dimension = dimension-term, { ( "+" | "-" ), dimension-term } ;
dimension-term = dimension-atom, { ( "*" | "/" | "%" ), dimension-atom } ;
dimension-atom = INT | code-value | code-name, ".", "len" | "(", dimension, ")" ;
object-view = ( "view" | "mutview" ), "<", place-type, ">" ;
place-type = "&", place-type | place-type-base, { "[", [ dimension ], "]" } ;
place-type-base = integer-type | range-type | array-type | object-view
                | ( place-path | family-name ), [ "<", place-type, { ",", place-type }, ">" ] ;
place-path = CORE-NAME, { ".", CORE-NAME } ;
place-parameters = "<", place-parameter, { ",", place-parameter }, ">" ;
place-parameter = CORE-NAME, [ ":", CORE-NAME ] ;
place-name = ( CORE-NAME | family-name ), [ place-parameters ] ;
record-layout = [ "open", "in", frame-word ], [ "repr", "C" ], [ "align", INT ], [ "allocator", "c", CORE-NAME, CORE-NAME ],
                [ "dispose", [ "clobbers_fp" ], ( "c" | "via" ), CORE-NAME ] ;
anchor = "anchored", place-type, [ "via", CORE-NAME ] ;
permissions = "derive", permission, { permission } ;
permission = CORE-NAME | "zero", "(", empty-field, { ",", empty-field }, ")" ;
empty-field = CORE-NAME, ":", ( signed-integer | CORE-NAME, ".", CORE-NAME ) ;
place-field = CORE-NAME, ":", place-type ;
struct-header = [ "mobile" ], "struct", place-name, [ "align", INT ] ;
record-header = "record", place-name, record-layout, [ anchor | "paired", CORE-NAME, CORE-NAME ]
              | "resource", place-name, record-layout, [ anchor ]
              | "host", CORE-NAME ;
(* GROUP-NAME is an unquoted identifier excluding read, order, repr, align, allocator, anchored, paired, vtable and derive.
   GROUP-TAIL is an unquoted identifier excluding derive. *)
selected-field = CORE-NAME, "(", ( "*" | GROUP-TAIL, { GROUP-TAIL } ), ")", ":", place-type ;
field-prefix = ( [ "read" ], [ "order" ] | "order", "read" ), [ GROUP-NAME, { GROUP-TAIL } ] ;
field-initializer = "=", ( signed-integer | scalar-member ) ;
record-field = field-prefix, ( place-field | selected-field ), [ field-initializer ] ;
(* The trailing unannotated group requires a places: default in the declaring file. *)
default-fields = ( [ "read" ], [ "order" ] | "order", "read" ), GROUP-NAME, { GROUP-TAIL } ;
packed-field = CORE-NAME, ":", CORE-NAME, [ "[", INT, "]" ] ;
(* The named static table or code family supplies field names in declaration order. *)
struct-field = record-field | field-prefix, "..", CORE-NAME, ":", place-type, [ field-initializer ]
             | default-fields, field-initializer ;
struct-fields = struct-field, { struct-field }, [ default-fields ] | default-fields ;
payload-fields = { CORE-NAME }, place-field ;
payload-item = payload-fields | place-type ;
place-case = CORE-NAME, [ "(", payload-item, { ",", payload-item }, ")" ] ;
logical-type-decl = indented-interface | indented-impl | indented-dynamic | indented-variant | [ "private" ], [ "mobile" ], record-header,
                    ( { record-field }, [ permissions ], NEWLINE
                    | NEWLINE, INDENT, { record-field, { record-field }, NEWLINE },
                      [ permissions, NEWLINE ], DEDENT )
                  | "packed", CORE-NAME, ( packed-field, { packed-field }, NEWLINE
                    | NEWLINE, INDENT, packed-field, { packed-field | NEWLINE }, DEDENT )
                  | struct-header, ( [ struct-fields ], NEWLINE
                    | NEWLINE, INDENT, { struct-fields, NEWLINE }, DEDENT )
                  | "type", place-name, "=", place-type, NEWLINE ;
braced-declaration = [ "pub" ], ( braced-function | braced-type | braced-provider | braced-interface )
                   | region-binding, ";" | braced-impl | signature-declaration, ";" ;
braced-signature = logical-signature | ":", CORE-NAME ;
braced-function = logical-introducer, place-name, [ progress ], braced-signature, ( frame-block | "=", logical-value, ";" ) ;
braced-type = [ "mobile" ], record-header,
              [ permissions ], "{", { record-field, ";" }, "}"
            | "packed", CORE-NAME, "{", packed-field, ";", { packed-field, ";" }, "}"
            | struct-header, "{", { record-field, ";" }, "}"
            | [ "mobile" ], "variant", place-name, [ anchor ], [ permissions ],
              "{", place-case, { ",", place-case }, [ "," ], "}"
            | "type", place-name, "=", place-type, ";"
            | dynamic-header, ( ";" | "{", [ dynamic-cases, [ "," | ";" ] ], "}" ) ;
braced-interface = ( "interface" | "dynamic" ), CORE-NAME, [ procedure-inputs ], "{", { interface-member }, "}" ;
interface-member = "type", CORE-NAME, ";" | [ "fn" ], CORE-NAME, [ progress ], [ braced-signature ], ";" ;
braced-impl = "impl", [ place-parameters ], place-path, "for", place-type, "{", { impl-member }, "}" ;
impl-member = "type", CORE-NAME, "=", place-type, ";" | CORE-NAME, "=", frame-word, ";" ;
progress = "[", "deadlock_free", "]" ;
template-effect-name = [ place-path, "." ], family-name, { ".", ( CORE-NAME | family-name ) } ;
effect-path = place-path, effect-target ;
effect-target = "@", ( CORE-NAME | INT ), { ".", CORE-NAME } ;
call-policy = "invoke" | "isolated" | "permit", "[", [ effect-path, { ",", effect-path } ], "]" ;
provider-effect = "effect", "pure" | ( "effect" | "nowait" ), effect-path, [ ":", CORE-NAME ] ;
provider-mode = "noescape", [ "ambient" | "default_fp" | "saved_fp" ] | "threadsafe", [ "noescape", [ "ambient" | "default_fp" | "saved_fp" ] ] | "transfer" ;
provider-target = ( CORE-NAME | family-name ), [ provider-abi ], [ "via", frame-word, [ "(", code-name, { ",", code-name }, ")" ] ]
                | "*", CORE-NAME, [ c-arguments ], c-function-result
                | ".", CORE-NAME, "(", c-pointer, ")", ( "value" | "nonnull" | "nullable" )
                | "const", CORE-NAME, ( "value" | "nonnull" | "nullable" )
                | "address", CORE-NAME, ( "nonnull" | "nullable" )
                | "defined", CORE-NAME, "value" | ( "sizeof" | "alignof" ), "(", CORE-NAME, ")", "value" ;
provider-abi = "thread_local" | "global" | [ c-arguments ], ( "value" | "zero" | "nonzero" | "nonnull" | "nullable" | "nonnegative" | "void" | c-end ) ;
c-arguments = "(", [ c-input, { ",", c-input } ], ")" ;
c-input = "_" | "fn", ":", CORE-NAME | [ "data", ":" ], c-pointer | "len", ":", C-BASE, "*"
        | ( "out" | "inout" ), ":", c-cell
        | "out", ":", CORE-NAME, "*", ".", CORE-NAME ;
c-cell = C-BASE, "*" | c-pointer, "*" ;
c-end = "end", "(", CORE-NAME, ")" ;
c-pointer = [ "const" ], C-BASE, "*" ;
c-function-result = "value", [ "(", C-BASE, ")" ] | "zero" | "nonzero" | "nonnegative" | "void" | c-end
                  | ( "nonnull" | "nullable" ), "(", c-pointer, ")" ;
braced-provider = "extern", "c", [ provider-mode ], place-name, braced-signature, "=", provider-target,
                  [ provider-effect ], ";" ;
parallel-call = "parallel", frame-word, frame-arguments, "|", frame-word, frame-arguments ;
lexical-function = ( lexical-head, frame-block | lexical-expression ), ";" ;
scoped-function = "using", [ "on", "fail" ], CORE-NAME, ":", place-type, ( ":=" | "=" ), [ "move" ], "fn" ;
lexical-binding = ( "let", CORE-NAME, [ ":", place-type ], "=" | CORE-NAME, [ ":", place-type ], ":=" ), [ "move" ], "fn"
                | scoped-function ;
lexical-head = lexical-binding, [ braced-signature | [ procedure-inputs ], "=>" ] ;
lexical-value-body = ( braced-signature, "=" | [ procedure-inputs ], "=>" ), logical-body-results ;
lexical-expression = lexical-binding, lexical-value-body ;
logical-statement = braced-assignment | conditional-rule, ";" | ( logical-binding | logical-chain | logical-locals ), ";" | logical-cleanup, ";" | static-bytes, ";" | "with", "ambient", frame-block
                  | "match", logical-value, "{", place-arm, { place-arm }, "}" | lexical-function | parallel-call, [ frame-successors | "either" ], ";"
                  | ( "return" | "fail" ), [ logical-results ], ";"
                  | ( "break" | "continue" ), ";"
                  | "on", "fail", ( frame-block | frame-statement )
                  | logical-places, ";" | logical-opening, frame-block | indexed-edit, frame-block
                  | "retry", frame-block | logical-iteration, frame-block
                  | ( frame-assignment | logical-update | logical-unit-update | logical-call-update | member-writes ), ";" ;

place-arm = CORE-NAME, [ place-bindings ], "=>", frame-block ;
indented-interface = ( "interface" | "dynamic" ), CORE-NAME, [ procedure-inputs ], NEWLINE, INDENT,
                     { ( "type", CORE-NAME | [ "fn" ], CORE-NAME, [ progress ], [ braced-signature ] ), NEWLINE }, DEDENT ;
indented-impl = "impl", [ place-parameters ], place-path, "for", place-type, NEWLINE, INDENT,
                { ( "type", CORE-NAME, "=", place-type | CORE-NAME, "=", frame-word ), NEWLINE }, DEDENT ;
dynamic-header = "dynamic", CORE-NAME, "=", place-type ;
dynamic-cases = place-field, { ( "," | ";" ), place-field } ;
indented-dynamic = [ "private" ], dynamic-header, NEWLINE,
                   [ INDENT, dynamic-cases, { NEWLINE, dynamic-cases }, [ "," | ";" ], NEWLINE, DEDENT ] ;
indented-variant = [ "private" | "sealed" ], "variant", place-name, [ anchor ], "=",
                   CORE-NAME, { payload-fields }, { "|", CORE-NAME, { payload-fields } }, [ permissions ], NEWLINE ;
```
<!-- grammar:end -->

### Expression grouping and evaluation

<a id="s-expr-001"></a>
**S-EXPR-001 - Precedence.** From tightest to loosest: postfix calls/member/index/`?`; prefix `!`, `-`, `~`, `await`; `* / %`; `+ -`; `<< >>`; `&`; `^`; `|`; `..`; `< <= > >=`; `== !=`; `&&`; `||`. Arithmetic, numeric bitwise and shift operators associate left. Operators within either comparison precedence level do not chain: `a < b < c` and `a == b == c` require explicit grouping. Range operators likewise do not chain. Assignment is a statement. Operands, callees and arguments evaluate left to right; boolean conjunction and disjunction short-circuit. Named call arguments MUST follow positional arguments and MUST NOT repeat a parameter.

In `if test then a else b`, each arm is a full expression. Use
`(if test then a else b) + c` to add `c` to the selected value.
[Conditional evaluation](#vc-002)

A range `a..b` is half-open: it visits `a` through `b - 1`, or no elements if `b <= a`. Iteration MUST NOT wrap its index. A pair or larger tuple uses commas; `()` is unit and `(x)` is grouping. Array literals are homogeneous and require an inferred or explicit element contract. An uncontextualized empty array is an error.

## Values, domains and representation

Choose the numeric contract at the boundary where the program receives or
publishes the value. A value function can name a domain such as `Count`. A
typed procedure can specify the storage width as well as the legal interval.
Both forms check intermediate results. The form of the operation determines
what the caller observes on failure.

<a id="vc-001"></a>
### VC-001 - Meaning and representation

Surface MUST preserve three properties of a value independently. Its meaning
determines how operations interpret it. Its contract determines which values
are legal. Its representation determines how a specific interface stores or
transports it.

| Source form | What the declaration determines | What an invalid checked operation does |
| --- | --- | --- |
| [Value domain](#s-numeric-001), e.g. `domain Count = 0..20;` | A nominal type with inclusive bounds. The value-function ABI transports it in a word. | A provably invalid constant is rejected. Failure of a runtime domain guard traps. |
| [Fixed integer or range](#fixed-integers-and-ranges), e.g. `range<0,20,u16>` | An interval and a physical integer type. A native typed export uses the declared width and signedness. | A checked operation takes its refusal edge, preserving the destination. |
| [Packed lanes](#packed-integer-lanes), e.g. `lane.add(a,b,8)` | Eight unsigned fields inside a word. The operation specifies the policy for each field. | Lane operations are total. A separate byte access checks the extent of the view. |
| [Floating place](#floating-values-in-logical-frames), e.g. `f32` | The precision of each operation in a logical frame. Private ambient operations select a host floating-point policy. | Conversions specify their own checks. See the [Core floating-point interface](../../core/spec/SPEC.md#vc-013). |

#### Prelude and library types

The [standard library proof](../../proofs/lean/ViveProofs/Libraries.lean) lists the operations of each maintained `surface/std` module and its documented Core provider. `Standard.load` captures the source closure. `Standard.certify` verifies each public declaration in that capture, deriving its functional contract for the expanded source and selected serial Reference worker. The checked inventory has 118 public operations across 11 modules. The integer ordering client instantiates the full unsigned word range. Collection laws assume their representation invariants and quantify over the indicated allocator policy. The deque iterator and range clients observe the loan’s length inside its scope. [Inventory and reader](../../proofs/lean/ViveProofs/Libraries/Standard.lean)

The S0 prelude defines `Unit` with its sole value `()`, `Bool` with
`true` and `false`, `Text` for valid UTF-8, and `Bytes` for octets.
`Option[T]` represents presence with `Some(T)` or absence with `None`.
`Result[T,E]` carries either `Ok(T)` or `Err(E)`. Test a `Bool` to branch,
and use an explicit conversion between text and bytes. Text equality compares
Unicode scalar sequences exactly, including their normalization. Byte
equality compares both length and contents. Collation and approximate numeric
comparison require separate operations.

In the candidate library contract, `Span[T]`, collections and tasks have
explicit access, dependency and ownership rules. An array literal constructs
a homogeneous `Vector[T]`, moving each element that requires a transfer.
Construction carries the `alloc` effect and traps on allocation failure.
Use a fallible constructor to recover. Availability of each library type
depends on the [selected target](../../docs/spec/CPU.md).

#### Built-in value types

In a value function, `word` spans 0 through 2⁶⁴ − 1. For widths
`w` of 8, 16, 32 and 64 bits, `u8` through `u64` span 0 through
2ʷ − 1. Their signed counterparts `i8` through `i64` span −2ʷ⁻¹
through 2ʷ⁻¹ − 1. Each is a distinct domain, including `word`
and `u64`. The [value ABI](#s-numeric-005) carries each in a word.
As with a declared domain, check every arithmetic intermediate.
To subtract two `u8` values and retain a negative result, write
[`i16(a) - i16(b)`](examples/value-widths.vive).

The prelude accepts `word` or `Word`, `bool` or `Bool`, `bytes`
or `Bytes`, and `words` or `Words`. Byte inputs require `view` or
`edit`. Word spans require `view`. A lexical type parameter or
nominal declaration shadows its exact spelling. The module reserves
`Bool`, which remains available as a lexical type parameter. With
`domain Word = 0..7;`, `Word(n)` checks that interval and `word`
still spans the full unsigned range. A helper named `u8` takes
precedence over the intrinsic conversion in its own module. Imported
conversions and numeric type parameters keep their original meaning.

#### Nominal integer domains

`domain Name = lo..hi;` declares a distinct integer type. Both endpoints
are inclusive compile-time integers and MUST satisfy `lo <= hi`. In the
[triangle example](examples/sum.vive), `Count` bounds the number of
iterations and `Total` bounds the accumulated sum. `Total(i)` converts
the index explicitly. Even domains with identical endpoints retain their
distinct names. A storage layout, wire format, signed transport or allocator
requires a separate contract.

An integer literal is exact until its context supplies a numeric type.
An operation can use a literal as a constant without first storing it in
the domain. Every stored, passed or returned value MUST fit. An unresolved
runtime number is an inference error. The compiler MUST NOT choose a default
width or allocate an arbitrary-precision integer to resolve it. Public
numeric boundaries require declared contracts.

Ordinary arithmetic checks each intermediate result in its resolved domain.
Overflow, division by zero and invalid conversions trap at runtime in every
build profile. The compiler rejects a provably invalid constant expression.
Division truncates toward zero and the remainder is `a - trunc(a/b) * b`.
For a built-in integer of width `w`, `+%`, `-%` and `*%` keep the low
`w` bits of the result. A signed integer interprets those bits in two’s
complement. The operators have the precedence of their checked counterparts.
A named domain supports wrapping when it spans the full unsigned word.
Saturation requires an operation with a saturation contract.

A trap ends the computation under the host policy, which determines cleanup.
Resource-sensitive code SHOULD use a library operation returning a checked
outcome when it needs to recover. An optimization MUST preserve the first
observable failure. To use a wrapping Core operation, the compiler must
establish that the result fits or emit the required guard. For example,
Core can compute both halves of a 64-bit product. The high half lets
Surface detect overflow before publishing the low half.
[Core word arithmetic](../../core/spec/SPEC.md#vc-001)

The required S0 numeric family consists of bounded integer domains.
Runtime exact integers, decimal types, units, floating-point value domains
and automatic compact storage each require their own arithmetic, codec,
layout and deployment contracts. The typed-procedure facilities below
specify their representations explicitly. See [signed domains](#s-numeric-005)
for word transport and [integer tool JSON](#s-tool-001) for exact CLI values.

#### Declaring a numeric domain

In a scalar-0 value function, the declaration `domain Name = lo..hi;` gives
an integer a name and two inclusive bounds. Two domains with the same bounds
are distinct types. The lower bound determines how to interpret a word during
arithmetic, comparison and conversion.

A single integer sets both bounds. For example, `domain Done = 0;` and
`domain Missing = -1;` each admit one value. The same carrier limits apply.

For the full interval of a built-in integer, use `word`, `u8`, `i8`,
`u16`, `i16`, `u32`, `i32`, `u64` or `i64` in place of the endpoints.
For example, `domain Delta = i16;` is equivalent to
`domain Delta = -32768..32767;`. The name after `=` specifies only the
bounds. The new domain has its own nominal identity and uses the same
word transport as the explicit interval.

An interval endpoint or singleton can select `min` or `max` from
one of those built-in intervals. For example, `domain NonZero = 1..word.max;`,
`domain Below = i8.min..-1;` and `domain Last = u8.max;` declare
1 through 2⁶⁴ − 1, −128 through −1 and the singleton 255.
These declaration constants use the built-in bounds even when a body
would resolve the same spelling to a local declaration.

In a value function, `T.min` and `T.max` give the inclusive
bounds of a visible integer domain. An import can supply the type, as in
`clock.Tick.max`. A local value at the first name takes precedence over
the type or import, including when a record has a field named `min` or
`max`.

A bound follows the [integer literal checks](../../proofs/lean/ViveProofs/Inference/Package/Intervals/Folding/Traversal.lean)
in its numeric context. Without a contextual domain, it supplies `T`.
When two bounds supply distinct domains, give the expression a domain or
convert an operand. For example, `u16.max > u16(u8.max)` compares both
bounds as `u16`. The following function returns 255.

```vive
pub domain Delta = i16;
pub width()->Delta { return Delta(i8.max) - i8.min; }
```

The [record projection theorem](../../proofs/lean/ViveProofs/Inference/Bodies/Records/Term.lean)
covers either selector when the receiver is a typed value.

In a [numeric template](#s-infer-003), a bound of the type parameter
uses the interval of each caller's exact nominal type. For example,
`pub last[T](x:T)->Bool => x == T.max;` tests its upper bound.
A [package scheme](#s-infer-005) may also use a fixed built-in
integer bound if the name denotes that built-in in the defining module.
The [substitution rule](../../proofs/lean/ViveProofs/Inference/Templates/Substitution.lean)
preserves qualified names when the first name also spells the parameter.

<a id="s-numeric-001"></a>

**S-NUMERIC-001 — Nonnegative domains.** The bounds MUST satisfy
0 ≤ lo ≤ hi ≤ 2⁶⁴ − 1. Both `word` and `u64` specify this entire interval.
The [tick example](examples/full-word-domain.vive) returns its input plus one.
Calling it with the largest tick traps on addition.

```vive
pub domain Tick = word;
pub next(n:Tick)->Tick { return n + 1; }
```

<a id="s-numeric-005"></a>

**S-NUMERIC-005 — Domains with negative values.** If lo < 0, the bounds
MUST satisfy −2⁶³ ≤ lo ≤ hi ≤ 2⁶³ − 1. A domain containing both −1 and
2⁶³ therefore fails admission. In the following example, `adjust(-5, 3)`
returns −2. `adjust(-1000, -1)` traps because −1001 lies below the lower
bound of `Balance`.

```vive
pub domain Balance = -1000..1000;
pub adjust(value delta:Balance)->Balance { return value + delta; }
```

The scalar-0 native interface transports each integer as a `uint64_t`.
A signed integer *x* travels as *x* modulo 2⁶⁴. For example, the word with
all bits set represents −1 in `Balance` and 18446744073709551615 in `Tick`.
The declared domain of each value determines its interpretation, including
across branches, comparisons, recursive calls and native result publication.
Core can order signed words by flipping the sign bit of each operand before
an unsigned comparison. An explicit domain conversion evaluates its input,
checks that the mathematical value fits the destination's signed or unsigned
word, then checks the destination interval. Converting a negative integer
to an unsigned domain or a value ≥ 2⁶³ to a signed domain fails.

A stored value, argument or return value MUST fit its declared domain.
A literal used directly as an operand may lie outside that interval if it
fits the domain's signed or unsigned word. For example, a negative-only
domain can multiply a value by the positive literal `2` if the product
fits. A signed literal outside −2⁶³ through 2⁶³ − 1 gives `S_CONSTANT`.
A nonnegative literal above 2⁶⁴ − 1 is unsupported. A runtime value needs a
resolved domain even when its bits fit in a word. Raw operation arguments,
count endpoints, allocation extents, collection capacities, byte windows,
host inputs and resources have their own admission rules.

#### Checking arithmetic and intermediate results

Ordinary binary arithmetic evaluates the left operand once, then the right
operand once. For each operation, check that the mathematical result fits
the transport word and then the resolved domain before making it available
to the next operation. An invalid intermediate in a constant expression
gives `S_CONSTANT`. At runtime, the first failing check traps and follows
the applicable capture or resource cleanup path. For instance,
`(n + 1) - 1` traps at the upper bound of `n` even though the final
mathematical value would equal `n`. Multiplication by zero and later
conversions also preserve earlier failures. [Constant evaluation](../../core/Vive/Surface/Elaboration/Constants.lean)

A numeric local, parameter or [single record field](#s-record-009) can be
updated in place with any `numeric-op` followed by `=`. In
`balance -= price + fee;`, compute `balance - (price + fee)` under the
ordinary domain checks, then assign the result to `balance`. The previous
value and the complete right-hand expression are each read once, in that
order. `balance++;` means `balance += 1;` and `row.count--;` means
`row.count -= 1;`. Both are statements. The two signs MUST be adjacent.
For `row.bits <<%= count;`, the masked shift uses the field's
integer width and the count's independent numeric domain. Indexed
byte stores retain their [separate syntax and checks](#s-library-020).
[Update cases](../tests/component/test_record_field_replacement.py)

| Operation | Nonnegative domain | Domain with negative values |
| --- | --- | --- |
| Addition | The low word of the sum must be at least the left operand. A smaller word indicates carry. | The signed sum must fit −2⁶³ through 2⁶³ − 1. |
| Subtraction | Require the right operand to be at most the left before subtracting. | The signed difference must fit −2⁶³ through 2⁶³ − 1. |
| Multiplication | The high word of the product must be zero. | The high word must be the sign extension of the low word after signed correction. |

For unsigned addition and multiplication the compiler may omit the transport
overflow check if sound upper bounds prove that the sum or product fits.
Use the actual value of an unstored literal when establishing those bounds.
Operand evaluation, intermediate failures and target-domain guards still
apply. For signed negation, the literal `-9223372036854775808` is valid in
a domain containing −2⁶³. Negating that value at runtime traps because 2⁶³
exceeds the signed maximum.

<a id="s-numeric-006"></a>

**S-NUMERIC-006 — Signed multiplication.** In the full signed domain,
multiplying −2⁶³ by 0 gives 0, and multiplying it by 1 gives −2⁶³.
Multiplying it by −1 or −2 traps, as does doubling 2⁶³ − 1.

Core's adjacent `mul` and `mulhi` operations produce the low and high
words of the unsigned product. Let `A` and `B` be the encoded input words,
and `sa` and `sb` their sign bits (0 or 1). The signed product has the same
low word and the corrected high word `(hi - sa*B - sb*A) mod 2^64`. It fits
in one signed word exactly when the corrected high word is 0 for a clear
low-word sign bit or 2⁶⁴ − 1 for a set sign bit. The correction uses
wrapping Core arithmetic internally. Apply the declared domain guard to
the low word after the sign-extension check. [Product derivation](../tests/numeric/signed/product/CONTRACT.md)

#### Dividing integers and selecting the remainder

<a id="s-numeric-002"></a>
<a id="s-numeric-007"></a>

**S-NUMERIC-002 and S-NUMERIC-007 — Division and remainder.** Both
operands must resolve to the same nominal numeric domain. `/` selects the
quotient *q* rounded toward zero, and `%` selects the remainder *r = a − q·b*.
For nonnegative operands with *b* > 0, *q* = ⌊*a/b*⌋ and 0 ≤ *r* < *b*.
For signed operands, a nonzero remainder has the sign of the dividend.
Thus `-7 / 3` gives −2 and `-7 % 3` gives −1 in the full signed domain.
Both operators have multiplicative precedence. A zero divisor gives
`S_CONSTANT` when both operands are constant. With dynamic operands,
including `x / 0`, a reached division by zero traps after evaluating the
operands. Branches and short-circuit operators determine whether the
division is reached.

Only the selected result must fit the word and the declared interval.
In the full signed domain, dividing −2⁶³ by −1 traps because the quotient
is 2⁶³. Taking the remainder gives 0. For the nonnegative domain
2 through 2⁶⁴ − 1, the lower bound determines which operation succeeds.

| Operands | Quotient (`/`) | Remainder (`%`) |
| --- | --- | --- |
| 2 and 3 | 0 falls below 2, so division traps | 2 is in range |
| 8 and 2 | 4 is in range | 0 falls below 2, so remainder traps |

Core `divmod` takes unsigned magnitudes, including 2⁶³ for the signed
minimum. Its quotient and remainder occupy distinct, initially vacant
destinations. A zero divisor keeps both vacant on the trap path. On success,
copy the selected magnitude and release both temporaries before checking
the selected result. For a positive signed quotient, require a magnitude at
most 2⁶³ − 1. Apply the quotient's sign for `/` or the dividend's sign
for `%`, then check the domain. Expanding `a % b` into Surface operations
on `a / b` would introduce a quotient check that could reject a valid
remainder. Constant folding MUST use the same rounding and selection.
[Nonnegative division cases](../tests/numeric/division/README.md) · [Signed division contract](../tests/numeric/signed/divmod/CONTRACT.md)

#### Combining bits

<a id="s-numeric-003"></a>
<a id="s-numeric-008"></a>

**S-NUMERIC-003 and S-NUMERIC-008 — Bitwise operations.** Binary `&`,
`^` and `|` take operands of one nominal numeric domain and return a value
of that domain. Use the literal's actual value, including outside the
declared interval. On signed values, these operations have the semantics of
infinite sign extension. The Core word operation represents the same result
for all admitted operands, so only the nominal bounds need checking.
For instance, `x ^ x` yields zero and traps in a negative-only domain.
A signed mask can be written `-1`. The unsigned maximum exceeds the signed
literal range.

Both operands evaluate once, left to right, even in `0 & rhs` or
`-1 | rhs`. A failure in `rhs` is observable. Constant folding checks
each intermediate. The logical operators `&&` and `||` take `Bool` and
short-circuit. Numeric operators reject `Bool` and distinct nominal domains.
Prefix `~x` flips the bits of the operand before any outer conversion.
For an unsigned built-in of width `w`, it yields `2^w - 1 - x`.
For a signed value, it yields `-1 - x`. A named unsigned domain uses
a 64-bit carrier even when its interval is written as `domain Octet = u8;`.
Use `~u8(x)` to flip eight bits. The nominal bounds apply to each
result, including the inner `~x` in `~~x`.
The parser uses `..` as a
separator in count loops and byte windows. [Precedence](#s-expr-001) · [Nonnegative bitwise cases](../tests/numeric/bitwise/README.md) · [Sign-extension contract](../tests/numeric/signed/bits/CONTRACT.md)

#### Shifting by a checked count

<a id="s-numeric-004"></a>
<a id="s-numeric-009"></a>

**S-NUMERIC-004 and S-NUMERIC-009 — Checked shifts.** The data determines
the result domain and signedness. A computed count requires its own numeric
domain, which an ordinary call constraint can supply. In `n << (1+2)`,
the count has no such context and gives `S_INFERENCE`. An explicit
`n << Count(1+2)` checks the addition in `Count`. A direct nonnegative
integer literal, including a parenthesized literal, can serve as a count
through the unsigned word maximum independently of the data domain. A direct
negative count literal gives `S_UNSUPPORTED`. Both operands must be numeric.

Evaluate data then count once each. Require `0 ≤ count < width` even
for zero data. Built-in integer data uses its declared width. A named
interval uses 64 bits. With constant data and count, invalid counts, lost
bits and results outside the domain give `S_CONSTANT` during folding.
With a dynamic `x:u8`, `x >> 8` traps after evaluation. Widen before
the shift, as in `word(x) >> 8`, to use a 64-bit carrier. Shifts associate
left and bind more loosely than addition and more tightly than numeric `&`.
[Precedence](#s-expr-001)

| Operator | Mathematical result | Core lowering after the count check |
| --- | --- | --- |
| `x >> k` | ⌊*x* / 2ᵏ⌋ | Use logical `shr` for unsigned data or `sar` at width 64 for signed data. |
| `x << k` | *x* × 2ᵏ | For unsigned data, require `x <= (U >> k)` with *U* = 2⁶⁴ − 1 before shifting. For signed data, shift left and require that shifting the result arithmetically right by *k* recovers `x`. |

Check the nominal interval after checking word fit. The unsigned threshold
is an internal bound, and the signed recovery check detects lost bits. In
the full signed domain, `-7 >> 1` gives −4 because right shift rounds down,
while `-7 / 2` gives −3 because division rounds toward zero. Shifting
−2⁶³ right by 63 gives −1, and `-1 << 63` gives −2⁶³. Both `1 << 63` and
shifting −2⁶³ left by one overflow that domain. Ordinary shifts check the
count before Core's masked shift operation. Rotations and modular counts
lie outside these two operators. [Nonnegative shift cases](../tests/numeric/shifts/README.md) · [Signed shift contract](../tests/numeric/signed/shifts/CONTRACT.md)

Use `<<%` and `>>%` on a built-in integer or a domain covering the full
unsigned word. These operators take the low `w` data bits and shift by
the count modulo the data width `w`. Left shift discards bits above that
width. Right shift fills the high bits with zeros for unsigned data and
with the sign bit for signed data. At width 64, `4 <<% 66` is 16. At
width 8, shifting −128 right by 9 gives −64. The count has the same
independent typing rules as for `<<` and `>>`. Convert a restricted
interval to a built-in integer and convert back to check the result.
In `x >> (k & 63)`, the intermediate result of `&` must fit
the domain of `k`. For `k = 64` in `1..127`, that result is zero, so the
expression traps before shifting. [Value function cases](../tests/component/test_shifts.py)

The CRC-32 examples combine bitwise arithmetic and shifts with borrowed
bytes, count loops and checked windows. The direct client reuses sixteen
checksum and window expectations. Scripted provider refusals belong to
the original client. [Provider client](../tests/algorithms/crc32/README.md) · [Direct client](../tests/algorithms/crc32/direct/README.md)

#### Carrying signed values through records, outcomes and loops

<a id="s-numeric-010"></a>
<a id="s-numeric-011"></a>
<a id="s-numeric-012"></a>
<a id="s-numeric-013"></a>

**S-NUMERIC-010 through S-NUMERIC-013 — Signed fields and loop bodies.**
Signedness follows the declaration of each scalar through a call and at
each transport boundary. A signed leaf and a full-range unsigned sibling
can therefore share a record.

| Rule | Where the check applies |
| --- | --- |
| S-NUMERIC-010 | A copyable record field retains its own nominal domain. Native value functions encode signed fields modulo 2⁶⁴ and check each field's signed bounds. [Record cases](../tests/numeric/signed/records/CONTRACT.md) |
| S-NUMERIC-011 | The outcome tag selects the payload to check. Inactive zero words are padding, even if zero falls outside the inactive domain. [Outcome cases](../tests/numeric/signed/outcomes/CONTRACT.md) |
| S-NUMERIC-012 | A count loop can compute with signed values. Its endpoint domain starts at zero, and an index requires explicit conversion to a signed domain. [Count cases](../tests/numeric/signed/counts/CONTRACT.md) |
| S-NUMERIC-013 | A count loop can carry copyable records and outcomes. Each reached intermediate and active leaf retains its own guard. [Compound loop cases](../tests/numeric/signed/copyable-counts/CONTRACT.md) |

A host input, borrowed byte or word view, resource or provider keeps its
own contract alongside these numeric values. [Signed arithmetic with borrowed bytes](../../core/tests/integration/packages/framed_files.py) · [Earlier numeric rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-numeric-010)

#### Evidence for signed arithmetic

The receipts below report finite observations through the CLI, Reference
interpreter, pointer interface and generated value interface at the listed
revisions. Their prebuilt Core executables have unknown build provenance.
The cases record independent expectations, the refusal files describe
rejected inputs, and the adoption records explain historical changes to
expected diagnostics.

| Operation | Tested revision and receipt | Independent fixtures |
| --- | --- | --- |
| Signed scalar | [`fdb4f5184`](../tests/numeric/signed/QUALIFICATION.json) | [20 histories](../tests/numeric/signed/CASES.json), [refusals](../tests/numeric/signed/NEGATIVES.json), [adoption](../tests/numeric/signed/ADOPTION.json) |
| Multiplication | [`22abcb041`](../tests/numeric/signed/product/QUALIFICATION.json) | [11 histories](../tests/numeric/signed/product/CASES.json), [refusals](../tests/numeric/signed/product/NEGATIVES.json), [adoption](../tests/numeric/signed/product/ADOPTION.json) |
| Division and remainder | [`7c13df9ed`](../tests/numeric/signed/divmod/QUALIFICATION.json) | [15 histories](../tests/numeric/signed/divmod/CASES.json), [refusals](../tests/numeric/signed/divmod/NEGATIVES.json), [adoption](../tests/numeric/signed/divmod/ADOPTION.json) |
| Bitwise operations | [`5c16646d0`](../tests/numeric/signed/bits/QUALIFICATION.json) | [10 histories](../tests/numeric/signed/bits/CASES.json), [refusals](../tests/numeric/signed/bits/NEGATIVES.json) |
| Shifts | [`540de79c5`](../tests/numeric/signed/shifts/QUALIFICATION.json) | [14 histories](../tests/numeric/signed/shifts/CASES.json), [refusals](../tests/numeric/signed/shifts/NEGATIVES.json), [adoption](../tests/numeric/signed/shifts/ADOPTION.json) |

#### Fixed integers and ranges

`i8`, `i16`, `i32` and `i64` are signed integers. Their unsigned
counterparts are `u8`, `u16`, `u32` and `u64`. The octet type is `u8`.
`word` has its own type identity. A `range<low,high>` uses the narrowest
integer type containing both inclusive decimal endpoints, signed when
`low` is negative. Specify a third argument to select the representation.
The checker rejects empty intervals and intervals that exceed the chosen
type. Type identity includes both the interval and its representation.
The full interval of a fixed integer denotes that integer type.

In a logical function, `T.min` and `T.max` denote the inclusive endpoints
of an integer type, including `word`, fixed integers, named ranges and their
aliases. Each endpoint acts as a mathematical integer literal in the receiving
context. For instance, `i64.min` fits an `i64` result and `u8.max` exceeds
an `i8` result. A local place named `T` takes precedence for field access.

Without a destination or a typed peer, a negative integer literal
infers `i64`. Both `low := i64.min` and `step := -2` bind signed
integers. Two integer literals that include a negative value compare
as `i64`, so `-1 < 0` holds even in wrapping arithmetic. The integer
`-0` has the same domain as `0`. [Native and source cases](../../core/tests/integration/source_forms/logical_calls/scalars.py)

```vive
type Score = range<-40,100>
type WideScore = range<-40,100,i32>

fn update(x delta:Score) -> result:WideScore = x + delta
```

`Score` fits in an `i8`. With inputs `90` and `10`, the intermediate
`100` fits and the conversion publishes it in an `i32`. With `90` and
`11`, the addition refuses before conversion because `101` exceeds the
upper bound. The generated C entry checks its restricted arguments and
publishes the result only on success.
[Source](../../core/tests/integration/integers/kernels.vive) ·
[Integer operations and examples](../../core/tests/integration/integers/README.md)

An integer read, arithmetic result or conversion can fill a known
integer destination when the destination admits the entire source
interval. This includes value arguments, constructor fields, results,
word indices, integer byte stores and truth tests. A positional frame
call widens a named input at dispatch, after evaluating its computed
operands. A byte store still checks whether the value fits its layout.
Arithmetic and any explicit conversion
finish in their own domains before the value widens. For a byte `i`,
`row[i + 1]` therefore refuses at 255 even if the row has 257 elements.
`row[i +% 1]` reads element zero instead. A fresh inferred variable keeps
the type of its initializer. An edit, transfer or loan retains its
original type. For a conversion that can refuse, use an explicit cast
or a checked record constructor.
[Integer example](../../core/tests/integration/integers/README.md)

A storage subscript accepts a signed integer. A negative completed
coordinate takes the existing refusal path before accessing storage.
For `i:i8`, `row[i + 1]` evaluates the addition at eight bits, including
its checked or wrapping policy. If `i` is −1, the resulting coordinate
is zero. Reads, writes and loans evaluate each coordinate once and
preserve effects completed before refusal.

When a logical call returns one fresh integer on success, its consumer
can widen the result. A fresh boolean result can also supply a word,
including through aliases. False yields zero and true yields one.
The call resolves its type arguments and finishes before the conversion.
If it refuses, the consumer makes no assignment.
This rule does not apply to a returned input or a result shared by both exits.

When two typed integer operands have different types, comparisons,
`+`, `-`, `*`, `/`, `%`, `+%`, `-%`, `*%`, `&`, `|` and `^` can use
one operand’s type if its interval contains the other interval.
For arithmetic, equal bounds retain the left operand’s type. Wrapping
and bitwise operations still require an unrestricted result. An integer
literal, a code member used as a literal, a shift count or the assignment
destination MUST NOT widen the arithmetic domain. Each inner operation
keeps its own domain and refusal behavior.
A conversion or procedure call supplies its resolved result type even
when its argument is a literal. At `v:u8` equal to 255, `1 +% v`
wraps to 0 and `word(1) +% v` widens `v` and yields 256.
For example, comparing a `u8` with an `i16` uses signed 16-bit order
because every byte fits an `i16`. To compare a `u8` with an `i8`,
choose a common type explicitly. Transparent integer aliases follow
the same rule. If the destination is a full integer type that
represents every possible source value, the conversion is total.
This holds for both implicit promotion and an explicit conversion,
including one into an occupied result slot. An explicit conversion
first evaluates its operand in the operand's own arithmetic domain.
If source and destination denote the same integer type, even a
restricted range, the conversion is a copy.
[Examples](../../core/tests/integration/integers/kernels.vive)

For a place whose integer domain is nonnegative, equality and
order against a literal in the same domain can compare word
encodings directly. This preserves the interpretation of each
operand and leaves the domain of arithmetic unchanged.
[Proof](../../proofs/lean/ViveProofs/Arithmetic/Widening.lean)

A comparison, membership test, logical negation, `&&`, or `||` can
produce `0` or `1` directly in a known integer destination whose
domain contains both values. An explicit integer conversion of the
same expression introduces no refusal edge when both values fit.
If the domain excludes either value, the explicit conversion still
checks the result. Operand evaluation retains its own types, effects,
short-circuit rules and possible failures.
[Pinned-page example](../../core/tests/integration/allocators/pins.vive)

In a logical function, `T.inf` is positive infinity and `T.nan` is a positive
quiet NaN for `f32`, `f64` or a transparent alias. Use `-T.inf` for negative
infinity. `f32.nan.bits` is `0x7fc00000` and `f64.nan.bits` is
`0x7ff8000000000000`. You can use `T.inf.bits` and `T.nan.bits` directly
in word expressions and instruction operands. As with integer endpoints,
a local place named `T` takes precedence for field access. Use `T.from_bits`
for a particular payload or a signaling NaN.

In a logical procedure, `f32.from_bits(raw)?` and `f64.from_bits(raw)`
interpret an unsigned word as an IEEE encoding. The binary32 form refuses
above `0xffffffff`. The binary64 form accepts every word. Reading `x.bits`
returns the encoding, including its sign and NaN payload. The pair uses
`fp.from_bits` and `fp.bits` without evaluating floating-point arithmetic.

An unrestricted fixed-width integer type has the same `T.from_bits(raw)`
spelling. It takes the low bits at the destination width through `int.bits`.
For example, `i8.from_bits(511)` is −1. Its `.bits` projection extends the
signed value to a 64-bit word, giving `0xffffffffffffffff`. Unsigned values
zero-extend. The checked integer conversion `T(x)` requires the value to
fit. Transparent type aliases select the same representation. Declared
callables, value receivers and record fields named `bits` retain ordinary lookup.
[Native bit transfers](../../core/tests/integration/source_forms/logical_calls/scalars.py)

Logical `fn` and physical `proc` expressions accept both `word(x)` and
`Word(x)` for an unsigned 64-bit conversion. A visible procedure with
the exact spelling takes precedence, including a lexical function.
In `word(read_id(..)?)`, a fixed-width result is evaluated in its own
type. After success, the checked cast publishes the unsigned word if the
value fits. Refusal of the call or cast leaves the outer destination
unchanged. A call returning a word directly keeps its declared publication
on either exit. [Conversion cases](../../core/tests/integration/source_forms/frame_places.py)

A narrower integer destination cannot replace the domain of an explicit
`word` conversion. For `n:i16`, `x:i32 := n` preserves negative values
and `x := i32(word(n)?)?` refuses them. `x:i32 := word(n)?` is invalid.
[Signed conversion example](../../core/tests/integration/source_forms/logical_calls/scalars.py)

A typed literal must fit. Checked arithmetic, shifts and casts preserve
the destination on refusal, including a zero divisor, an unrepresentable
result or an invalid shift count. Signed quotient truncates toward zero.
Signed right shift extends the sign bit. Comparisons respect the operands'
signedness. Wrapping arithmetic, masked shifts and bitwise operations
require the full integer domain. Logical procedures accept a count of
any integer type. A nonnegative count literal may use the full word
range. With data of width `w`, `<<` and `>>` require
`0 ≤ count < w`, and `<<%` and `>>%` use the count modulo `w`.
For word data `w = 64`. For example, if `x:i8` is −128 and `k:word`
is 9, `x >>% k` is −64 and `x >> k` refuses.

Prefix `~x` evaluates `x` once and flips every bit of its integer type
before any conversion to the destination. For a `u8` equal to 1,
`word(~x)` is 254. For a signed integer, `~x` is `-1 - x`.
A bare integer literal or a static word expression uses 64 bits.
To complement a restricted value, convert it to a full integer type first.
[Evaluation and promotion](../../core/tests/integration/source_forms/logical_calls/scalars.py)

In a logical body, `T.bit_width` is the width in bits of the declared
integer or floating representation. A restricted integer range keeps
the width of its carrier, even when the allowed values fit fewer bits.
For width `w`, `T.bit_mask` is the word with the low `w` bits set.
`T.msb_mask` has only bit `w - 1` set.
For integers, `T.min.bits` and `T.max.bits` give the respective
endpoints as full words, with sign extension for negative values.
For integers, `T.is_signed` is 1 if that carrier is signed and 0
otherwise. A range of nonnegative values stored as `i16` is signed.
`word.from_bits(x)` preserves all 64 bits of a word.
For a floating type `F`, the following names give integer literals.

| Type | `F.bit_width` | `F.fraction_bits` | `F.exponent_bits` | `F.exponent_bias` |
|---|---:|---:|---:|---:|
| `f32` | 32 | 23 | 8 | 127 |
| `f64` | 64 | 52 | 11 | 1023 |

These properties resolve through transparent aliases and declaration-family
arguments. A local place with the same root name keeps its field access.

#### Select bits of a scalar

In a logical function, `x.bits[start,width]` returns a word. Bit zero
is the least significant bit. Write `x.bits[start]` for one bit or
`x.bits[..width]` for the low bits. The width must be an integer
literal from 0 through 64 after source expansion.

A scalar with a concrete representation of width `w` also supports
`x.msb`, `x.low`, and `x.high`. They select bit `w - 1`, the low
`w / 2` bits, and the high `w / 2` bits, respectively. Each result
is a word. The width comes from the checked receiver type, including
an indexed element or the result of a call. A record with these names reads
its declared field. In a signed integer, the selected bits belong
to the original stored value, before sign extension. In a float,
`x.msb` is the sign bit, including on zero and NaN.

The receiver is read once before the start. For a word, `x.bits`
is the value of `x`. An unrestricted integer or float supplies its
`.bits` representation, including sign extension for negative integers.
A call supplies the representation of its actual result type.

The start follows the word index rules. A checked shift refuses a
start above 63. Wrapping arithmetic reduces the start modulo 64.
After shifting right, the result keeps the low `width` bits. Positions
past bit 63 contribute zero. For example, `i8.from_bits(255).bits[60,8]`
is 15. Width 64 keeps the whole shifted word. Width 0 returns zero
after the same operand evaluations and shift check. A sequence field
named `bits` keeps its ordinary indexing and window rules.
[Native and source checks](../../core/tests/integration/source_forms/logical_calls/scalars.py)

#### Packed integer lanes

Write `lane.OP(a,b,k)` or `lane.OP(a,k)` with static width `k` of 8,
16 or 32 bits. Lane zero occupies the least significant bits of the word.
In a value function, the inputs and result use one full unsigned word
domain. If the program imports a module called `lane`, ordinary name
resolution applies.

Each lane computes independently. For example, adding `1` to the low
byte of `0x01ff` with `lane.add(a,b,8)` yields `0x0100`. The low byte
wraps to zero and the next byte keeps the value one. Saturating operations
clamp each field. `avg` and `avg_up` use the exact sum and round the mean
down and up respectively. Logical shifts reduce the count modulo `k`.
Widening and packing take the narrower width. Reductions include all
product bits and wrap at 64 bits. Lane operations are total and have
no memory effects. [Packed operation table](../../core/std/packed-words.md)

#### Packed fields in byte views

`Word(data.u32be[at])` reads four bytes from a readonly `Bytes` parameter
at byte offset `at` in big-endian order. It first checks the byte extent
and then checks conversion into the named domain. Packed reads support
16, 24, 32, 48 and 64 bits with `le` or `be` byte order. For one byte,
write `Word(data[at])`.

<a id="ordinary-scalar-view-libraries"></a>
#### Scalar and view libraries

Import these modules explicitly. They compose ordinary checked source
operations and require no additional Core instruction or native grant.

- [std.be](../std/be.vive) and [std.le](../std/le.vive) operate on
  unsigned fields of one through eight bytes at the start of a view.
  Select an offset with a call-local window. Each module declares its
  own nominal `Width`, `Word` and `Error` types.
  `read(view input:Bytes,width:Width)` returns `Result[Word,Error]`.
  `write(edit output:Bytes,width:Width,value:Word)` returns
  `Result[Width,Error]`. A short view yields `Err(0)`. After checking
  length, the writer returns `Err(1)` if the word exceeds the field
  width. Either error preserves the bytes. A successful write fills
  exactly `width` bytes in the selected order, including zero padding.
  Invalid domain inputs and invalid windows fault before the operation
  returns a tag. [Big-endian cases](../tests/stdlib/be/CONTRACT.md) ·
  [Little-endian cases](../tests/stdlib/le/CONTRACT.md)
- [std.words](../std/words.vive) accepts an unsorted readonly `Words`
  view. `total(view input:Words)` sums unsigned values and faults on
  overflow. `count(view input:Words,key:Value)` counts matching values.
  Both return zero on empty input. `find(view input:Words,key:Value)`
  returns the first view-relative `Found(Index)` or a successful
  `Missing` alternative. For a sorted view, see [std.search](#s-library-044).
  [Word-view cases](../tests/stdlib/words/CONTRACT.md)
- [std.order](../std/order.vive) supplies `min`, `max`, `same`, `less`
  and `within`. All arguments share one inferred nominal numeric domain
  and use its signed or unsigned comparisons. `within` includes both
  endpoints and returns false for reversed bounds. These pure value
  functions require no comparator callback. [Order cases](../tests/stdlib/order/QUALIFIED.md)

#### Floating values in logical frames

Logical frames can use Core's `f32`, `f64` and `fp.*` operations at the
declared precision. Scalar-0 value functions transport bounded integers
and Bool through words. The availability of floating operations therefore
depends on which source form supplies the expression.
[Core storage types](../../core/spec/SPEC.md#vc-007) ·
[Core floating-point interface](../../core/spec/SPEC.md#vc-013)

A private ambient operation can use the native caller's rounding mode,
sticky flags or contraction settings. Declare it in the module and grant
that module when exporting the native entry. For example,
`private ambient dot f32.expr x0*x1 + x2*x3` takes four binary32 inputs.
Call it with `invoke dot a b c d result ?`. Logical headers use the Core
`Source.Ambient` parser and can also use a checked call such as
`x = add(x,y)?` after declaring the operation. The caller must satisfy
the usual input occupancy, origin and grant requirements.

| Operation | Inputs and results |
| --- | --- |
| `private ambient phase f32.native_expr [cos(x0), sin(x0)]` | `invoke phase angle cosine sine ?` publishes both results on success. A predicate returns a word and can share a result list with a float, as in `[x0 < x1, x0*x1]`. |
| `from_i32(xN)`, `from_u32(xN)`, `from_i64(xN)`, `from_u64(xN)`, `from_f32(xN)`, `from_f64(xN)` | Each consecutive index has one source kind. Integer arguments travel as words. The worker checks 32-bit inputs before conversion, including canonical sign extension for signed values. The exponent for native `ldexp` and `scalbn` uses this signed 32-bit representation. |
| `private ambient widen f32.from_f16_bits` and `private ambient narrow f32.to_f16_bits` | Convert between an unsigned IEEE binary16 encoding carried in a word and an `f32`. The `native_from_f16_bits` and `native_to_f16_bits` forms select the driver's ordinary floating policy. |
| `ambient_f32_trunc_u32`, `ambient_f64_trunc_u32`, `ambient_f32_trunc_u64`, `ambient_f64_trunc_u64` | Return an unsigned word when the integer part fits the selected width. Refusal occurs before native conversion, preserving the flags and leaving the result vacant. |

Ambient formulas also support exact `bits` constants, conditional selection
and admitted native math names. `call_expr` and `native_expr` select a
private scalar calling policy. `region_expr` uses a native loop when
its geometry passes preflight and falls back to the original worker
otherwise. A single comparison such as `private ambient below f32.region_expr x0 < x1`
can supply a word in the data pass, 1 for true and 0 for false. If a
preflight decision depends on that word, the planner selects the ordinary
worker. See [native loop arithmetic](../../core/spec/SPEC.md#native-loop-arithmetic)
for eligible operands and floating-point status. Mixed helper parameters
preserve the public word ABI.
Generated includes restore the enclosing compiler's floating settings.
Reserved math C symbols preclude conflicting foreign exports. The
conditional RISC-V control adapter has its own RV64D qualification.
See the [Core floating reference](../../core/spec/SPEC.md) for target
requirements and failure behavior, the [host rule](#vc-013) for the
native region, and the [local integration receipt](../../docs/research/results/native-expression-integration-linux-20261117.json)
for the scope of the native checks.

## Bindings, expressions and control flow

<a id="vc-002"></a>
### VC-002 - Evaluation and control

#### Return one expression

A value function can replace `{ return expression; }` with
`=> expression;`. A direct `=> match ...;` returns from each selected arm
as in `return match`. The expression has the same type, evaluation order,
effects and ownership obligations as the explicit return. A public function
still declares `-> Type`. A private helper may [infer a copyable result](#s-infer-004).
An effect annotation precedes either body. The marker `=` keeps its meaning
for [Core provider bindings](#s-library-001). [Example](examples/concise.vive) · [Body grammar and source positions](../../proofs/lean/ViveProofs/Parser/DefinitionBody.lean)

In a value function, `if test then a else b` evaluates the `Bool` test
once. Only the selected arm runs. The checker requires the same type
for both arms and checks both arms for effects and ownership. In return
position each arm returns directly. Inside another expression the result
must be copyable. An enclosing type or a typed arm can determine its
type. For example, in `n + (if flag then 1 else 2)` both literals have
the type of `n`.

A [raw byte or word read](#s-library-018) needs a known numeric domain
when its arm is checked. A declared return type, an annotated binding
or a typed arm can supply it. Arithmetic unifies its operands later.
For `n:Count`, write `n + (if ready then Count(input[i]) else 0)`.

#### Binding a value and updating a place

In a value function, `name := expression;` evaluates the initializer
before introducing the name. Add `: Type` to supply a missing type
context. A name can be declared once in a scope. A nested scope may
shadow it, and resolution follows lexical scope. If the declarations
conflict, diagnostics SHOULD identify both. Assignment with `=`
requires an existing writable place and preserves its type, ownership
and dependencies. The [frame procedure](#physical-frame-procedures)
form has separate rules for introducing named places.

Bindings, assignments, calls and returns duplicate a value only when
its copy contract permits duplication. An ownership transfer moves the
value and its duty to finalize it. Before overwriting a live owning
place, move its previous value or use an admitted disposal operation.
[Ownership and finalization](#vc-004)

Operands and arguments evaluate left to right. Boolean `&&` and `||`
short-circuit. In a value function, `if` and `while` require a `Bool`.
For operator grouping and named arguments, see [precedence](#s-expr-001).

#### Control transfers and live values

At a loop header the checker knows which places are live and what they
depend on. Every edge returning to the header must restore those facts.
A `break`, `continue`, return or propagated error must account for every
duty it carries out of the body. A non-unit function supplies a value
on every successful returning path. A diverging computation has no
terminal receipt.

`return` exits the nearest function or spawned body. An enclosing block
or task scope still applies its cleanup or join policy. A child’s
`break` and `continue` can only target a loop inside that child.
In a value-returning procedure, a bare `return;` takes the ordinary
failure exit without publishing a value. Pending owners follow the usual
failure cleanup rules. [Outcome contracts](#vc-003)

#### Counted loops

<a id="s-iter-001"></a>
<a id="s-iter-002"></a>
<a id="s-iter-003"></a>
<a id="s-iter-004"></a>
<a id="s-iter-005"></a>
**S-ITER-001 through S-ITER-005 - Serial count iteration.**
`for i in ..endpoint { body }` and `for i in 0..endpoint { body }` both
evaluate the endpoint once before introducing the index. The captured
endpoint and index share one exact numeric domain. Its lower bound is
zero and its upper bound fits an unsigned word. The singleton domain
`0..0` is valid. The index binding is immutable and local to the body.
Assigning to the variable that supplied the endpoint leaves the captured
count intact.

```vive
module spec.counts;

domain Count = 0..4;
domain Total = 0..6;

pub sum_before(n: Count) -> Total {
    total := 0;
    for i in ..n {
        total += Total(i);
    }
    return total;
}
```

For `n = 4`, the indices are `0, 1, 2, 3` in that order and the
function returns `6`. For `n = 0`, the body runs zero times and the
function returns `0`. The domain declaration includes its upper bound.
The loop range excludes its endpoint. [Count example](examples/count-iteration.vive)

Fallthrough and `continue` increment the index exactly once. `break`
and return bypass the increment. Nested loop transfers target the
innermost loop. Every reached increment fits because the previous
index was strictly below the captured endpoint. Other domain guards
still apply, including the guard on `total + Total(i)` above.

The body may use signed computations, nested calls, retained views and
acquisitions. Admission checks the live duties on each backedge, break,
return and refusal. Earlier limits on the number of owners in a caller
or helper belong to the tested revisions. Independently indexed, editable
or consuming sequence elements have their own [candidate traversal
contract](#vc-014). [Iteration and resource cases](../tests/component/test_iteration_local_transitions.py) ·
[Earlier iteration rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-iter-002)

#### Linked and recursive procedures

Surface supplies Core with each procedure's input, success and refusal
contexts. Core checks the linked graph, including explicit slot bindings
and private by-value words. A source module uses its declared package
or file entry contracts. A Core procedure imported from a file can
use a Surface body and retain its physical frame and linker name.
[File-authored procedures](../../core/spec/SPEC.md#file-authored-procedures)

Recursive calls obey the same exit masks, read-only permissions, loans
and inherited effects as other calls. In a private positional call
graph, a cycle propagates type equalities. Every inference hole still
needs consistent ground constraints. Admission checks those constraints
and permits recursion without a termination guarantee.
[Core evaluation and control](../../core/spec/SPEC.md#vc-002)

A callee’s private `val` copy is local to that invocation. Core may
certify repeated or literal scalar inputs to an immutable host-read
helper when the helper writes only its destination. The check preserves
source snapshots, selected `Count` and `Bool` guards, and the declared
scalar and borrowed-byte host signatures.
[Core preservation boundary](../../core/spec/SPEC.md#vc-002) ·
[Focused controls](../../core/bench/scalar-inputs/host-reads/README.md)

## Functions, outcomes and failure

<a id="vc-003"></a>
### VC-003 - Every outcome has a contract

A value function declares the type of the value it returns. When that type is `Result[A,E]`, the function can complete normally with either `Ok(a)` or `Err(e)`. A logical procedure declares the places that are live on each of its two ordinary exits. A checked operation can also trap while evaluating a value. The caller handles these events at different points.

| Event | What the caller observes |
| --- | --- |
| A value function returns `Ok(a)` or `Err(e)` | The caller receives the selected tag and its payload. It can [match or propagate the result](#s-result-001). |
| A procedure takes its refusal exit | The caller follows the refusal continuation with the places declared live on that edge. A [shared package declaration](#mapping-values-to-core-exits) can map each exit to a constructor. |
| Evaluation traps | The active cleanup policy runs. No fresh result is published. Who holds a resource at that point depends on [when the argument was transferred](#declaring-and-calling-a-value-function). |

In the [returned-match example](examples/returned-match.vive), `choose(0)` returns `Err(0)`. Its caller enters the `Err` arm and computes a quotient. With `mode = 0` the quotient is 10. With `mode = 1` the denominator is zero, so evaluating the arm traps. A nonzero input selects the `Ok` arm and skips the division.

#### Bind the two exits of a call

`match try f(inputs)` evaluates one call. Supply its live inputs in the usual modes. Write one `ok` arm and one `err` arm in either order. Within each arm, bind the results in the order declared on that exit, including any returned taken inputs. The bindings are local to the arm. Use `..` to fill named roles and `_` to drop a result if its type permits disposal. An empty exit uses the bare tag. In `match try(x)` and `match parallel(x)`, the parenthesized argument belongs to a procedure named `try` or `parallel`. The match selects on its returned value.

For `fn classify(take job:Job, reject:word) -> accepted:word ! reason:word, job`, the refusal returns the job in its original slot. The [caller](../../core/tests/integration/source_forms/logical_calls/results.py) binds it under a new name.

```vive
  match try classify(move offer, reject)
    err(code, recovered) =>
      unpack recovered n
      return n +% code
    ok(id) => return id
```

A failure while computing an input follows the caller's refusal path. After entry, the selected arm receives exactly the declared exit payload. No tagged object is constructed. For two workers, [match both exits](#join-two-procedures).

#### Declaring and calling a value function

A value function starts with its name. The `fn` keyword introduces a [logical procedure](#s-frame-002). Ordinary public value functions MUST expose closed parameter and result types. An explicit [numeric scheme](#s-infer-003) closes its dependent types at each requested instance. A private function can use [monomorphic inference](#s-infer-001) when the module determines one exact contract. The S0 candidate assigns unit to an omitted result. In the scalar-0 profile, [S-INFER-004](#s-infer-004) permits an omitted private result when its copyable type is determined. A declaration without a body must identify an interface requirement, a declared host binding or an explicit [checked library binding](#s-library-001).

Adjacent parameter names share the group's mode, type and any origin.
For example, `view left right:Bytes, lo hi:N` declares four inputs in
that order, with read access to both byte views. A comma ends the group.
In `x, y:N`, only `y` has an explicit type. The usual inference rules
apply to each untyped parameter separately. Calls still separate their
arguments with commas.

An argument that transfers ownership changes who must settle the resource. A call proceeds in this order.

1. The caller evaluates the arguments in source order. A nested call may return an owner that the caller holds temporarily while evaluating the remaining arguments.
2. Before transfer, every taking argument must still refer to a distinct live duty, identified by its lexical binding. The caller handles cleanup if evaluating an argument or checking an access window fails.
3. At entry, the callee takes custody of the transferred duties, including during its input range checks. A retained loan stays outside implicit cleanup.

#### Returning a Result and propagating an error

<a id="s-result-001"></a>
<a id="s-result-002"></a>
<a id="s-result-003"></a>
<a id="s-result-004"></a>
<a id="s-result-005"></a>
**S-RESULT-001 through S-RESULT-005 - Results and propagation.** In `Result[A,E]`, `Ok` carries a value of the exact type `A`, and `Err` carries a value of the exact type `E`. A caller can forward a Result with the identical contract, match both constructors, or bind and copy a copyable Result. A scalar Result crosses the value-function boundary as a tag and a payload word. The tag determines the case, including when the payload is zero or false.

Postfix `?` evaluates its Result operand once. For `Ok(value)`, the enclosing expression continues with `value`. For `Err(error)`, the enclosing function returns the error. Propagation requires identical error types. Each marked owner follows its own cleanup policy. The checker rejects a path that discards an unmarked obligation. [Result cases](../tests/results/README.md)

[Earlier result rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-result-005)

#### Constructing and matching a sum

<a id="s-outcome-001"></a>
<a id="s-outcome-002"></a>
<a id="s-outcome-003"></a>
<a id="s-outcome-004"></a>
<a id="s-outcome-005"></a>
<a id="s-outcome-006"></a>
<a id="s-outcome-007"></a>
**S-OUTCOME-001 through S-OUTCOME-007 - Closed alternatives and refutable patterns.** A nominal `sum` declares distinct cases in order and must contain at least one case. Each case declares an ordered payload, which may be empty. The expected type selects a bare tag. A constructor such as `Choice.Item(n)` supplies its own nominal type. For an imported public sum, use the lexical qualifier, as in `r.Choice.Item(n)`. A call such as `r.Item(n)` still selects the declared member of `r`. A helper's name must differ from every alternative of its own result type. Construction evaluates payloads in source order. A trap in any payload prevents publication of the result.

Copying a sum preserves its tag and payload independently of later assignments. A `match` evaluates its operand once and handles each alternative exactly once, in any order. A pattern binds exactly as many fields as the case declares, and the bindings are local to the arm. Use `_` to ignore a copyable field. A refutable binding such as `Ok(n) := helper() else return Err(0);` makes `n` available to the continuation on success. The other path must return or transfer control to an enclosing loop. In a value function, an `if` or `else` branch, a match arm and the `else` of a refutable binding can each use a single explicit return. Its semicolon closes the return, and its scope is the same as a block containing that return.

A refutable binding may take owners from its selected alternative when every other alternative has only copyable fields. Bind each owner by name. Opening a stored owning sum consumes it on either path. The selected owners have the same transfer, cleanup and exit obligations as in an explicit match. A borrowed resident still requires a lexical match arm. If a refusal returns an owner, name it in a match arm as well.

At a value-function export, the tag is the zero-based declaration index. Storage following the tag has room for the widest payload. A sum of nullary cases occupies just the tag. The caller supplies valid active leaves and zero inactive padding. The wrapper stages the output in the same nominal layout. Public inputs require explicit contracts. A private input can use exact [monomorphic inference](#s-infer-002). [Alternative examples](../tests/structured/README.md)

[Earlier outcome rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-outcome-001)

<a id="s-outcome-008"></a>
<a id="s-outcome-009"></a>
<a id="s-outcome-010"></a>
<a id="s-outcome-011"></a>
<a id="s-outcome-012"></a>
<a id="s-outcome-013"></a>
<a id="s-outcome-014"></a>
<a id="s-outcome-015"></a>
**S-OUTCOME-008 through S-OUTCOME-015 - Compound payloads and returned matches.** A copyable alternative can interleave scalars, booleans, records and other copyable alternatives. Each field binds at its declared type. Every type reachable through a public contract must be public. A Result's error can itself be a copyable record. Active leaves occupy consecutive positions in declaration order. Copies and matches preserve the nominal contract. A failing field guard prevents publication of a partial fresh result.

A match arm can contain a block or a single explicit return. In `return match work { Ok(x) => x; Err(e) => e; };`, the outer return applies to both arms. The match evaluates `work` once, then computes the selected arm's value. Ordinary exhaustiveness, payload binding and return-type checks apply.

[Earlier outcome rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-outcome-008)

<a id="s-outcome-016"></a>
<a id="s-outcome-017"></a>
<a id="s-outcome-018"></a>
<a id="s-outcome-019"></a>
<a id="s-outcome-020"></a>
<a id="s-outcome-021"></a>
<a id="s-outcome-022"></a>
<a id="s-outcome-023"></a>
<a id="s-outcome-024"></a>
<a id="s-outcome-025"></a>
<a id="s-outcome-026"></a>
<a id="s-outcome-027"></a>
<a id="s-outcome-028"></a>
<a id="s-outcome-029"></a>
<a id="s-outcome-030"></a>
<a id="s-outcome-031"></a>
<a id="s-outcome-032"></a>
<a id="s-outcome-033"></a>
**S-OUTCOME-016 through S-OUTCOME-033 - Expression matches.** An exhaustive `match` can supply a scalar, record or copyable alternative wherever an expression is required. The expected type or an arm with an independently known type determines the result. Every arm must produce the same nominal type. A constructor payload in an arm is evaluated in that arm's lexical scope, after tag selection. The paths that rejoin must preserve the duties held on entry. Copying the result leaves owners and unrelated loan lifetimes with their existing holders and scopes.

A match can appear alongside live resources, in a marked scope, inside an iteration or while evaluating an argument. A helper can call providers and perform resource operations when its contract and the duties at the join permit them. This rule applies to private callers, public functions and imported helpers. A call closes temporary windows and references before the caller resumes. An arm that returns, traps or propagates a Result follows the cleanup path for that event. [Expression and record cases](../tests/component/test_record_field_scopes.py)

[Earlier outcome rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-outcome-016)

#### Constructing, updating and unpacking a record

<a id="s-record-001"></a>
<a id="s-record-002"></a>
<a id="s-record-003"></a>
<a id="s-record-004"></a>
<a id="s-record-005"></a>
**S-RECORD-001 through S-RECORD-005 - Copyable products.** A record declaration gives the type its identity and names its fields in order. Construct a value by supplying all fields in that order. Nesting must be acyclic. Two declarations with identical layouts are distinct types. Every copy has its own logical field values. Every type reachable through a public record's fields must be public. A private record can be used inside its defining module and behind a wrapper that returns copies.

In a braced module, a value record can use built-in integer and
Boolean fields. Name the record in a value
function, as a field of another value record or as a sum payload,
as in `sum Range { Empty, Limits(Interval) }`. A fresh binding
such as `r := Interval(lo, hi);` also selects the value layout.

A return, argument or typed binding can supply an outcome type.
For example, in `mode() -> m.Mode { return Count(true); }`,
`Count` can be a tag from the imported module. That call leaves
a physical record named `Count` available to its clients. A call
in such a position selects a value record on its own only when
the module has no imports and the constructor name is neither
a local sum tag nor one of the Result tags `Ok` and `Err`.

Adjacent field names share the type after the colon. In the
[interval example](examples/value-record.vive), `lo hi:u8;` declares
`lo:u8; hi:u8;` in that order. All names must be distinct across
the record. Construct it with `Interval(lo, hi)` and read
`limits.lo` and `limits.hi`.

A public, unmarked record whose fields all use unshadowed `word`,
`bool` or integer widths is available to both value and place
functions. For example, if `types` exports
`pub record Count { value:word; }`, import it with `import types as t;`
and construct it with `c := t.Count(n);`. A value function can
`return c.value;`. A place function can consume `c` with
`unpack(c, out);`. The place declaration preserves field order and
has the ordinary record permissions. The rule also applies through
a package interface. Layout modifiers, field markers and nominal
field types keep their own contracts.

In a [mixed module](examples/mixed-records.vive), each remaining bare record
has its own layout. A value use also selects the records reached
through that record’s fields. Declaration order does not affect
the choice. Place records with explicit layout markers, type
parameters or place-only fields retain the [typed layout](#vc-007).
An unrelated value function leaves a physical record available
to local place functions and their clients.
[Record selection proof](../../proofs/lean/ViveProofs/Grammar/Lexer/Mixed.lean)

A field that names a local domain, sum or value record can select
the value layout in a data-only library. For example, after
`pub domain Channel = u8;`, the declaration
`pub record Sample { channel:Channel; reading:u16; }` exports
a value record. The field name alone cannot select the layout.
A type name also used for a primitive place type, such as `word`,
remains ambiguous without a value use.

`(left,ready) := expression;` evaluates the expression once and binds its fields in order. Use a trailing comma for a one-field pattern. A pattern must have the exact arity. Distinct names bind independent values. An underscore discards a copyable field. A copyable record can be used alongside retained views, hosts and resources. Its metadata identifies the defining types and field order. [Declarations and records](../tests/records/README.md)

[Earlier record rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-record-001)

<a id="s-record-009"></a>
<a id="s-record-010"></a>
<a id="s-record-011"></a>
**S-RECORD-009 through S-RECORD-011 - Field updates.** A copied field can be replaced with an expression of its exact declared type. Evaluate the right side, including its calls, guards and propagation, before replacing the field. Other fields retain their values. Effects of completed calls remain visible. A field update in a marked scope follows the scope's assignment rules for duties and cleanup. [Field cases](../tests/component/test_record_field_scopes.py)

[Earlier record rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-record-009)

<a id="s-record-012"></a>
<a id="s-record-013"></a>
<a id="s-record-014"></a>
<a id="s-record-015"></a>
<a id="s-record-016"></a>
<a id="s-record-017"></a>
<a id="s-record-018"></a>
<a id="s-record-019"></a>
<a id="s-record-020"></a>
<a id="s-record-021"></a>
<a id="s-record-022"></a>
<a id="s-record-023"></a>
**S-RECORD-012 through S-RECORD-023 - Ownership and nested products.** A by-value record stores scalars, finalized resources, records, named alternatives and Results in declaration order. If any field owns a resource, the whole record is an owner and occupies one Core place. A public record requires publicly accessible field types. Generated alternatives and Results can themselves own records.

Construction transfers the owning fields. A bound record permits reads of copyable metadata. Unpacking moves every field into a distinct lexical binding. Copying, discarding or overwriting an owned field is invalid. A consuming parameter uses `take`. A constructor, an argument of the exact nominal type, a propagated result or a nested call can transfer the record. A helper can return the record it received. Each transferred value must still be live at the point of transfer.

Cleanup opens the active owning fields and settles them in reverse declaration order. This includes fields acquired while evaluating earlier arguments if a later argument fails. Public visibility alone gives no native ABI for an owning record. The optional worker report for a record with one buffer is specific to that adapter. [Composition fixture](../tests/modules/composition/entry.vive)

[Earlier record rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-record-012)

#### Passing a copyable record through a native entry

<a id="s-record-006"></a>
<a id="s-record-007"></a>
<a id="s-record-008"></a>
**S-RECORD-006 through S-RECORD-008 - Record transport.** A value-function native wrapper flattens a copyable record in recursive field order. It checks each scalar's domain and each Boolean's encoding. For an outcome, it uses a declaration-order tag and storage for the widest alternative. Before entry it validates the supplied tag, the active leaves and the zero padding. A trap prevents publication of fresh output. Both lowering strategies use the same layout and nominal identities.

The `native_words` metadata identifies `word-leaves-v1`, logical parameter names, offsets and widths, result width and physical formal names. `record_words` gives each field's relative position once per record. A logical `repr C` record uses its own C object convention. A copyable record parameter in a value function is passed by value without a `view`, `edit` or `take` qualifier. The selected entry determines the ABI, even if another argument borrows bytes or another procedure owns resources. [Record calling convention](../tests/records/native/CONTRACT.md)

[Earlier record rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-record-006)

#### Mapping values to Core exits

A package module can declare a procedure once and supply an `implements` definition in either language. A Surface call preserves nominal parameter and result types, declared effects, evaluation order and value snapshots. By default, returning either outcome constructor, including `Err`, takes the Core success exit. A shared declaration can instead associate each Core exit with a distinct constructor and its live payload slots. The Surface implementation must establish that no additional checked failure can escape this mapping. An ordinary Core fault follows its unwind path. [Mixed package guide](../../core/design/packages.md#mix-surface-and-core-procedures)

| Core form | Publication rule |
| --- | --- |
| `stage results` at the start of a typed producer | The producer can write named success-only scalars as it computes them. Success publishes the values. Refusal publishes its declared results and preserves any earlier writes to mutable inputs. The signature describes both exits. [Core source rule](../../core/spec/SPEC.md#vc-003) |
| `-> joined` at a call | Both ordinary exits lead to one block. Staged values publish only on success. Core checks the live owners and borrows on each incoming edge. [Core call example](../../core/spec/examples/shared-call-target.vive) |
| `_` as a typed scalar result argument | The caller discards an unused scalar that is vacant on entry and on refusal. The callee executes and takes its ordinary exit. A Surface call that exports a named result must publish its matching Core value on the declared outcome. [Core call rule](../../core/spec/SPEC.md#vc-003) |

#### Taking a resource and receiving an owning variant

A provider can return `Result[T,E]` on two physical exits. A direct
match can consume those payloads without constructing a stored variant.
If an implemented function, a local binding or a field stores an owning
result, the compiler declares its private variant.

A mixed module can import a value function that constructs such a
result. When its argument or result needs private storage, the compiler
lowers the function with the caller's layout. Each independently loaded
module retains its own private types and construction rights.

An owning provider result can carry an opaque resource or a named alternative. Its storage must be vacant on entry and live only on success. Every visible tag and substituted payload must agree with the checked Core nominal, including concrete type arguments and declared resources. Providers of the same linear Surface type must agree on the stored Core nominal. Construction of a provider-defined opaque variant belongs to its provider. A taking input is consumed on both ordinary exits. Retained views and immutable resource references survive.

A private Core prototype can supply a named Surface sum as one checked, success-only nominal variant. The connector accepts retained word parameters with their exact names and independent Surface snapshots. The standalone consuming profile also accepts one explicit private `take` input of an exact opaque, nongeneric, unanchored ordinary Core type. This profile excludes loans, paired inputs, host-owned inputs and constrained or generic inputs. The provider is scoped to the defining module of each owner. A module-local consumer may expose a copying wrapper. A public source contract exposes the nominal identities of its owner payloads.

| Point in the call | Custody and continuation |
| --- | --- |
| Argument evaluation and narrowing | The caller still holds the input's cleanup duty. |
| Core refusal after transfer | The provider MUST have settled the input. Surface follows the enclosing modeled trap. A second settlement or a synthetic `Err(0)` would violate the contract. |
| Core success after transfer | The provider MUST have consumed the input and published the owning variant. The caller can match it immediately or store it across other operations. A stored value moves once with its tag, live payload and exact nominal type. |
| Selected arm | The arm receives its resource bindings and must settle or transfer them on ordinary exit. A guard that traps uses the active arm's declared finalizers. |

The public word ABI carries copyable scalars with their declared tag and payload domains. The consuming profile keeps owning values inside the module and requires explicit settlement on ordinary exits. The buffered-writer qualification exercises six original histories and three separate cleanup controls with a synchronous receipt protocol. Its evidence covers the controlled provider's handoff. OS behavior and asynchronous completion require their own evidence. [Consuming-input contract](../tests/resources/buffered-writer/uncertainty/README.md) · [Runtime qualification](../tests/resources/buffered-writer/uncertainty/QUALIFIED.json) · [Collection and resource examples](../tests/libraries/variant-results/)

#### Inferring a private signature

Monomorphic inference determines one type for a parameter or result across all uses of the function. When two callers need distinct nominal numeric types, declare a [numeric scheme](#s-infer-003). When the available constraints leave the type ambiguous, write the annotation.

<a id="s-infer-001"></a>
**S-INFER-001 - Private scalar parameters.** In scalar-0, a private parameter may omit `: Type` when the module's calls and bodies determine its exact type. Conflicting nominal domains, conflicting Boolean and numeric uses, and unconstrained parameters all reject, including in an unused function. The compiler resolves conversion contexts after call and body constraints. Declaration order cannot choose the domain. Multiple incompatible contexts for an unresolved conversion operand require an annotation. Ordinary public value functions specify parameter and result types. [S-MODULE-004](#s-module-004) derives an entire forwarding signature from a selected imported public contract.

An expected type on a record field or a propagated `Result` is retained while the receiver’s type is unresolved. In `drive(item) -> A { return item.field + sink(Read(item)); }`, the return type constrains the arithmetic and the field. The call can then resolve the procedure whose parameter gives `item` its record type. An annotated local `value:A := item?;` supplies the corresponding constraint for propagation. [Delayed projection](../../proofs/lean/ViveProofs/Inference/Discovery/Projection.lean)

A replacement of a scalar local can constrain the result of a private helper. The checker also uses the declared type of a record field being assigned and revisits the assignment once the receiver’s type becomes known. Independently inferred scalar components propagate through chains of replacements at the end of an inference round. [Inference examples](../../core/tests/unit/SurfaceInference.lean)

In `inc(n) -> Tiny { return n + 1; }`, the result type fixes `n` to `Tiny`. In `narrow(n) -> Tiny { return Tiny(n); }`, calls can establish a distinct input domain because the conversion supplies the return type. A second incompatible caller is an error.

An origin annotation follows an explicit parameter type. For example, `edit it:d.Iter@q` ties the iterator to parameter `q`. Use a bare name for an inferred scalar. The parser rejects an orphaned marker such as `f(n@)`. [Parameter grammar](#read-the-grammar) · [Iterator parameters](#s-loan-001)

<a id="s-infer-002"></a>
**S-INFER-002 - Exact private copyable inputs.** A private function with a body MAY omit the type of a copyable Result, named alternative or closed record when calls, typed locals, replacements or the result contract determine its complete nominal type. Direct forwarding and local aliases can carry that information. All calls and uses MUST agree, even for an otherwise unused input. For example, the return annotation determines the type of `work`, allowing a caller to supply a contextual constructor.

```vive
pass(work) -> Result[Value,Error] { return work; }
```

An outcome constructor or match requires a known outcome type. A record constructor names its declaration. A projection requires a known record type even if its field name appears unique. A projection from an unresolved input rejects with `S_INFERENCE`. A missing field on a known record rejects with `S_TYPE`. A replacement by an independently typed copyable value can establish the input’s type. For example, assigning `Pair(2,3)` to an input fixes its type to `Pair`. An outcome tag alone cannot supply its enclosing type. The compiler solves these constraints to a fixed point before checking every use, replacement, payload, return and duty. Owners, owning outcomes, access modes, public inputs and Core prototype inputs require explicit contracts, subject to the private view rule below. Scalar conversions retain their own inference rules. [Outcome inference cases](../tests/inference/outcomes/README.md) · [Record inference cases](../tests/records/inference/README.md)

<a id="s-infer-004"></a>
**S-INFER-004 - Private value return contracts.** A private monomorphic value function with a braced or concise body and no authored effects MAY omit `-> Type`. Before body checking, its result and each input passed by value MUST have an exact copyable type. Eligible types are intrinsic Bool, numeric domains, records, named sums and Results. A `view` input MUST declare its type or meet [S-INFER-008](#s-infer-008). Each `edit` or `take` input MUST declare its type. All access and custody rules still apply. Public, interface, provider and generic declarations require a result contract. A matching interface can supply an inherited signature. Inferred returns cannot transfer ownership or expose borrowed descriptors.

A record or qualified sum constructor supplies its nominal type. A typed caller can determine a helper’s complete outcome type, including the types of both payloads of a Result. In [the pair example](examples/private-value-returns.vive), `Pair(a,b)` determines the result of `pair`. The declared result of `select` determines the result of `choose`, so its body can use `Ok` and `Err` without repeating the contract.

All calls and returns must agree, including across chains of helpers. The checker validates every branch and use regardless of declaration, branch or call order. Conflicting types reject with `S_TYPE` even if their layouts or ranges match. An unresolved result rejects with `S_INFERENCE`, including in an unused helper. A bare number, a conversion around the call or an outcome tag alone cannot determine a complete nominal type. If an unqualified returned call shares its name with an outcome tag, the result context determines its meaning. The tag can come from any linked sum, including a private sum in an imported module. This rule also applies in returned conditional and match arms. If the context remains ambiguous, write the result type on the helper. A helper cannot share a name with an alternative of its own result.

Discovery precedes body checking, without speculative body checks or generic requests. An already resolved helper can supply the type of a [match arm](#s-outcome-022). A local match binding with only untyped literal results needs a type at the binding site. A later use cannot establish it. Ordinary guards, effects, custody, API closure and native admission apply. A private body edit MUST invalidate the inferred signature and dependent checked output, even with identical public headers. [Scalar example](examples/private-scalar-return.vive) · [Copyable signature tests](../tests/component/test_private_value_signatures.py) · [Earlier scalar-only qualification](../tests/inference/private-scalar-returns/QUALIFIED.md)

<a id="s-infer-008"></a>
**S-INFER-008 - Private readonly resource inputs.** Under [S-MODULE-023](#s-module-023), a private monomorphic helper with a braced or concise body MAY omit a resource input’s type if it writes `view`. Each input is checked independently. For example, `query(view vec queue) -> Counts` can accept a vector and a deque. The group shares a mode. Its unannotated members need not have the same type. Public, interface, provider and generic declarations require explicit input types, even if linking hides them.

Before body checking or numeric defaults, calls and uses MUST determine one exact named Surface resource at each such position. The resource needs a prepared ordinary Core carrier and a selected finalizer that takes that exact resource and returns a scalar Result. Identical carriers do not establish nominal identity. Ambiguous or conflicting input types reject. A scalar, record, owning outcome, host or view descriptor cannot fill a resource view position. Write the type on `view data:bytes`, `view values:words` and each `edit` or `take` input.

The inferred view remains borrowed. The helper cannot alias it, reassign it or pass it for editing or taking. The ordinary rules for calls, effects, live duties and [loop exits](#s-iter-004) apply. [Resource view cases](../tests/component/test_private_resource_view_inference.py) · [Grouped view case](../tests/component/test_private_value_signatures.py) · [Earlier single-view qualification](../tests/inference/private-resource-views/QUALIFIED.md)

<a id="s-infer-009"></a>
**S-INFER-009 - Results for private resource views.** The result can be a scalar, a record or an outcome, including a sum with record payloads. A helper with an inferred resource view MAY also omit its result type under [S-INFER-004](#s-infer-004). The checker validates the complete nominal result, its active payload and the custody of every input. After `import std.vector as v;`, the call in `size(view xs) => v.len(xs);` determines the vector input and the copyable result `Result[v.Count,v.Refused]`. Returning ownership requires an explicit result type. An inferred view cannot escape as a result. [Result cases](../tests/component/test_private_view_query_results.py) · [Earlier scalar and flat-sum qualification](../tests/inference/private-resource-view-results/QUALIFIED.md)

#### Specializing a numeric value function

<a id="s-infer-003"></a>
**S-INFER-003 - Numeric value schemes.** A bracketed scheme specializes for each requested tuple of nominal numeric domains. Equal bounds on different domains produce distinct instances. Before any request, the compiler checks visibility, lexical bindings and admissible declaration form. For each requested tuple it checks the types, effects, domains and body. An instance records the declaration, substitutions and requesting source site. Its generated name is reserved. A public scheme is a source contract. Use a concrete wrapper for a native entry. A required archived body must match its published contract, and a body edit invalidates dependent instances even if its signature is identical. Logical `fn` generics use [angle brackets](#s-frame-002).

[Earlier infer rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-infer-003)

<a id="s-infer-007"></a>
**S-INFER-007 - Numeric predicates with intrinsic Bool results.** A private template, public Surface scheme or required self-contained package definition MAY return intrinsic Bool. Each route retains its parameter and closure restrictions. In `less[Bool](a b:Bool) -> bool`, the inputs share the numeric binder and the result is intrinsic Bool. A declared type named `bool` shadows the lowercase spelling. This predicate rule excludes other fixed numeric results, Results, records, owners, views and additional effects or custody.

The call in `run` below requests `earlier` with `T = N` because both arguments have type `N`. The expression has type Bool.

```vive
module numeric_predicates;
pub domain N=0..9;
pub earlier[T](a:T,b:T)->Bool { return a<b; }
pub run(a:N,b:N)->Bool { return earlier(a,b); }
```

Each call MUST resolve a fresh numeric request from exact binder-argument constraints, both during expression checking and private signature discovery. The expected Bool result cannot select or default the numeric type. Bare numeric arguments without a known numeric type reject with `S_INFERENCE`. Fixed Bool parameters have independent types. The instance key consists of the defining declaration and exact nominal `T`.

The [match arm scan](#s-outcome-022) MAY use the checked Bool result type without requesting an instance, checking its body or inferring its arguments. Ordinary checking then visits every arm once, determines `T` and checks the requested instance, including its effects and arithmetic. Literal-only numeric matches and calls returning generic `T` still need an independent type. Public queries retain the declared contract and canonical origin. The compiler checks unused schemes for admissible form and defers dependent typing until a request. Concrete wrappers use the guarded word ABI for logical Bool. [Predicate cases](../../surface/tests/inference/numeric-predicates/README.md) · [Adopted case](../../surface/tests/inference/numeric-predicates/ADOPTION.json) · [Qualification](../../surface/tests/inference/numeric-predicates/QUALIFIED.md)

In [std.order](../std/order.vive), `min` and `max` return the caller's exact nominal `T`. The predicates `same`, `less` and inclusive `within` return intrinsic Bool. Reversed interval endpoints yield false. All numeric arguments must have the same nominal type. Vendor the module explicitly or import its required package definition. [Library checks](../tests/stdlib/order/QUALIFIED.md)

#### Shipping a numeric definition in a package

<a id="s-infer-005"></a>
**S-INFER-005 - Required numeric definitions in package artifacts.** A package interface MAY carry a public scheme as a required source definition when the function is pure and self-contained, with one explicit numeric binder. Every parameter is a value of that binder or an intrinsic Bool under S-INFER-006. The result is the binder or an intrinsic Bool under S-INFER-007. A zero-parameter definition needs an exact caller or result context. Free type names in the header and body must still denote intrinsics in the completed module. A nominal declaration that would capture one is rejected before packing or restoring the definition. This package profile excludes helper, import, provider and effect dependencies, other fixed parameter and result types, and bodyless schemes. Private and source-only schemes have their own profiles.

1. **Pack.** Each required row MUST contain exactly one authored definition and its canonical package and module origin. Unicode source coordinates MUST select the original declaration bytes. Several schemes and ordinary members can share an interface. Serialization sorts the rows deterministically and preserves the wire format of scheme-free interfaces. Required definitions MUST survive packing without optional summaries or concrete bodies.
2. **Load.** Before any request, reload MUST use the ordinary parser and check the row name, origin, module, unique declaration and supported form. Malformed payloads, duplicate or conflicting names and lexical failures reject even with zero requests. Dependent typing waits for a concrete domain.
3. **Instantiate.** Each downstream call MUST request a fully checked instance at the caller's exact nominal type, which can be private to the caller. Workers MUST distinguish consumer packages and be emitted into their local source units. The archived declaration retains its canonical identity without requiring the original file. Concrete wrappers retain their native signatures, guards and provider permissions.
4. **Rebuild.** The logical `module/*` dependencies MUST include the required definition bytes. A body edit invalidates requested instances and dependent cache output even if the header is identical. Optional summaries cannot authorize stale reuse. [Package design](../design/package-numeric-schemes.md) · [Frozen cases](../../surface/tests/inference/package-numeric-schemes/README.md) · [Qualification](../../surface/tests/inference/package-numeric-schemes/QUALIFIED.md)

<a id="s-infer-006"></a>
**S-INFER-006 - Intrinsic Bool package auxiliaries.** A required numeric definition MAY interleave fixed intrinsic Bool parameters with its numeric binder parameters. Every parameter MUST have an explicit value type. A binder named `Bool` or `bool` takes precedence for that spelling only. A fixed Bool argument is evaluated as an ordinary value and must match its parameter type. Its value has no part in the specialization key. Numeric arguments require the exact nominal binder type. The result MUST be the binder unless S-INFER-007 applies. The package follows the same packing, preflight, routing and freshness rules. The six manual histories use two-input wrappers that compute Bool in Surface. Their coverage is limited to that call form. [Frozen cases](../../surface/tests/inference/package-bool-auxiliaries/README.md) · [Manual expectations](../../surface/tests/inference/package-bool-auxiliaries/EXPECTED.json) · [Adopted case](../../surface/tests/inference/package-bool-auxiliaries/ADOPTION.json) · [Qualification](../../surface/tests/inference/package-bool-auxiliaries/QUALIFIED.md)

For the original inference cohorts, refusal histories and implementation notes, consult the [archived outcomes chapter](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/spec/SPEC.md#functions-outcomes-and-failure).

## Ownership and finalization

<a id="vc-004"></a>
### VC-004 - Custody survives every path

Each live resource that cannot be copied has one owner. The owner has a duty to finish an operation through a permitted transition or pass that duty to another owner. A move transfers the duty and preserves the resource's identity. A return can transfer a duty to the caller, including as an owned retry or pending value. The checker MUST reject a path that loses the duty. For example, freeing a buffer says nothing about whether the external operation using it has completed. [Core custody rule](../../core/spec/SPEC.md#vc-004)

At a branch join, all paths that continue must agree on which duties are live. A branch that returns must account for its own duties. An expression match that rejoins and a loop that starts another iteration must preserve the incoming duties. A loop body can acquire fresh owners if it settles or transfers them before the next iteration.

| If you need to… | Start with |
| --- | --- |
| Designate cleanup for a resource supplied by Core | [Opaque owners and finalizers](#s-owner-001) |
| Call a provider that returns an owner on either exit | [Provider transitions](#s-owner-002) and [argument modes](#s-owner-004) |
| Choose which error to return when cleanup can fail | [Marked bindings](#s-owner-012) |
| Use an element or iterator tied to its collection | [Lexical resident loans](#s-loan-001) |
| Consume a pending duty tied to a caller's view | [Private units](#s-owner-007) |
| Compose provider operations with different success and refusal frames | [Forwarding](#s-owner-008), [continuations](#s-owner-009), [nested calls](#s-owner-010) and [terminal handlers](#s-owner-011) |

#### Following an owner through a call

In this function, each successful `b.open` gives the caller a box. Each refusal leaves the caller responsible for any box it acquired earlier. [Complete client](../../surface/tests/modules/composition/entry.vive) · [Box operations](../tests/modules/composition/boxes.vive)

```vive
pub consume(n:b.Value)->b.Value {
  match b.open(-1) {
    Err(_) => { return 0; }
    Ok(first) => {
      match b.open(-2) {
        Err(_) => { done := b.close(first); return 0; }
        Ok(second) => { return b.finish(first,second,n); }
      }
    }
  }
}
```

On the first refusal, the function can return immediately. On the second refusal, it closes `first` before returning. On success, `b.finish` takes both boxes and becomes responsible for them. The caller has discharged its duties on all three paths.

<a id="s-owner-001"></a>
#### S-OWNER-001 - Declaring an opaque owner and its finalizer

The experimental synchronous `--core-library` profile accepts a private declaration such as `resource Handle using finish;`. Here `Handle` MUST resolve to an opaque, nongeneric ordinary Core nominal type. This implicit binding excludes host-owned types, types with exposed fields, borrowed owners, shared-view anchors and paired roots. The declaration explicitly selects `finish`. A resource flag or matching exit masks alone grant no cleanup authority. For a generic Core operation with explicit `word` arguments, use the [private instance rules](#s-library-002).

A private acquisition prototype has no body and returns `Result[Handle,Error]`. Its Core frame has a vacant place for the owner on entry. Success fills that place. Matching `Ok(handle)` transfers custody to the arm, which must consume or transfer `handle`. Refusal creates no owner and checks the scalar error payload against its domain. An unused scalar success word carries no application payload. The acquisition can also appear in a marked binding, a return or an owning argument under [procedure composition](#s-module-023).

For the original prototype with a single owner, its nominal type and mode identify the Core formal uniquely. The Surface parameter may have a different name. Scalar inputs must match their Core names and are passed as snapshots. Source argument evaluation and Core formal placement each follow their own declared order. Each scalar `Result` arm retains its domain guard and reconstructs any explicitly declared singleton payload. An `edit` prototype retains exclusive custody of the same owner on both ordinary exits. A `take` prototype consumes its input on both. An operation can separately publish an owner through a [declared transition](#s-owner-002). A [call-scoped query](#s-library-024) can borrow a word-buffer owner through an immutable reference and drop that reference on either ordinary exit.

**Choosing a terminal operation.** A designated finalizer MUST have exactly one taking input, the declared owner, and return a `Result`. It MUST consume the owner on success and on refusal. Both result arms MUST be free of owned resources, including resources inside products or sums. Suppose an operation consumes a handle and repacks it into a fresh output place. Calling that operation explicitly is valid if the caller matches the result and settles or transfers its new duty. Designating it as the finalizer would leave that duty without an owner. The checker reports `S_RESOURCE` at the finalizer name after `using` with the message “resource finalizer must consume its owner without returning an owned value on either exit”. Select a terminal operation for `using` and keep the repacking call explicit.

This rule applies to every designation, including an unused declaration. A copyable cleanup value can satisfy it. [S-OWNER-016](#s-owner-016) places further restrictions on scalar payloads and physical outputs for its particular transition. The [independent finalizer cases](../tests/resources/finalizer-owned-results/CONTRACT.md) distinguish owned outputs on either exit, a valid explicit repack and a copyable scalar payload of 5. The [receiver](../tests/resources/finalizer-owned-results/check.py) exercises that scalar control. Copyable record and named payloads require separate qualification. The [adopted expectations](../tests/resources/finalizer-owned-results/ADOPTION.json) and [original replay record](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/spec/SPEC.md#s-owner-001) identify the old tools, initial failures and later observations.

**When cleanup runs.** The designation supplies cleanup for a modeled Surface trap while the owner is live. Use explicit calls and matches for ordinary completion, or choose a [marked binding](#s-owner-012) for ordinary error propagation.

| Event in the synchronous profile | Effect on the duty |
| --- | --- |
| Arithmetic or a domain guard traps while the owner is live, or a checked shared Surface helper takes its trap continuation | The selected finalizer runs once. Either ordinary finalizer outcome resumes the trap without publishing caller outputs. The discarded trap-cleanup payload receives no further domain guard. |
| Evaluation of an argument traps before a consuming call | The caller still owns the resource and runs its finalizer. |
| A consuming call returns, then its payload fails a domain guard | The caller has already transferred the input. The guard MUST NOT trigger a second finalization of that input. |
| An ordinary `Result` propagates through `?` | The enclosing `Result` must have the exact error type. The error path closes active resident loans and cleans up marked owners from innermost to outermost, using the duties live **after** the operand returns. A live unmarked duty requires explicit settlement or transfer. |

The trap rule covers modeled Surface behavior. Core faults, native faults, process death, asynchronous cancellation and completion of a remote protocol have separate boundaries. Ordinary exit metadata alone cannot establish fault freedom.

Both emitters use typed Core calls and nominal local slots. The linked graph MUST pass Core admission, retain the client's imports and supply any foreign grant for the original declaring module. The public word-only export ABI keeps these owners inside the generated program. The [original source and replay guide](../tests/resources/owned/README.md) describes the first, single-owner profile. Its [thirteen-case oracle and holdouts](../../docs/spec/results/surface-owners.json) and the [direct-owner replay](../../docs/spec/results/surface-owner-direct.json) cover the tested exits, wrapper-free binding and mixed argument order. Use [S-MODULE-023](#s-module-023) for current rules on composing acquisitions, helpers and loops.

<a id="s-owner-002"></a>
<a id="s-owner-003"></a>
#### S-OWNER-002 through S-OWNER-003 - Returning an owner from a provider

A provider prototype maps each alternative to the places live on its corresponding Core exit. For example, a taking operation can return the original owner on refusal and a replacement on success. The two exits can publish different owner types. For each exit, check which inputs survive, the types of the active payloads, their finalizers and any remaining protocol duties. Physical word layout alone cannot identify the owner or authorize its transition.

A match takes custody of the active owning fields before it checks guarded scalars. A borrowed field keeps its declared backing. When reasoning about cleanup, distinguish a provider's refusal exit, an ordinary returned error and a trap during payload validation. [Provider examples](../tests/modules/composition/provider.vive) · [Earlier transition rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-owner-002)

<a id="s-owner-004"></a>
<a id="s-owner-005"></a>
<a id="s-owner-006"></a>
#### S-OWNER-004 through S-OWNER-006 - Passing owners to helpers

Each resource argument must identify the live binding of the declared nominal type. Its defining module and name determine identity, even when another type has the same layout. The mode determines which operations the callee can perform.

| Mode | Custody across the call |
| --- | --- |
| `view` | The caller retains custody. The callee may read through the view. Passing it to an `edit` or `take` parameter is invalid. |
| `edit` | The callee has exclusive access and may mutate the resource. The owner remains live on both exits. |
| `take` | The caller transfers the innermost group of live duties together in source order. The call can also take scalar, host or view arguments. Its declared exits determine which owners return. |

Nested acquisitions and calls compose if their ownership contracts agree. A short-circuit expression cannot consume an owner on just one path that reaches the same join. A loop back edge preserves the entering custody state, and each exit must account for the duties live there. A pending duty without a permitted finalizer needs an explicit transfer or settlement. [Composition with boxes and loops](../tests/modules/composition/boxes.vive) · [Earlier helper rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-owner-004)

#### Finalizing marked owners on refusal

<a id="s-owner-012"></a>
<a id="s-owner-013"></a>
<a id="s-owner-014"></a>
<a id="s-owner-015"></a>
<a id="s-owner-016"></a>
**S-OWNER-012 through S-OWNER-016 - Marked failure and iteration-local ownership.** Write `using keep handle := acquire(args);` or `using replace handle := acquire(args);` when acquisition returns `Result[Owner,Error]`. On success, `handle` belongs to the enclosing lexical block. To leave that block successfully, the body must explicitly consume or transfer the owner. On acquisition refusal, cleanup starts with the previously acquired owners and the error from `acquire`.

The acquisition error must have the enclosing Result’s error type. Each finalizer consumes its owner on both ordinary exits. With `using replace`, the finalizer’s error type must also match the enclosing Result. With `using keep`, it may differ because the current error survives. Cleanup visits each remaining marked owner exactly once, starting with the most recently acquired. After each finalizer returns, its binding determines which error continues to propagate.

| Binding | Finalizer succeeds | Finalizer refuses |
| --- | --- | --- |
| `using keep` | Preserve the current error | Preserve the current error |
| `using replace` | Preserve the current error | Use the finalizer's error |

Provider payloads must satisfy their declared domains even when cleanup discards the value. An invalid payload traps. `Err(0)` is an ordinary error.

An explicit error return or postfix `?` with the exact enclosing error type starts cleanup **after** the operand returns. The operand can occur in an assignment, a field update, an argument or a return. Propagation ends active resident loans before finalizing owners. Every unmarked duty must already have a disposition. If argument evaluation fails before transfer, the caller still owns the pending arguments. Once a consuming call takes them, the callee owns them even during its entry guards, and the caller removes those duties from its cleanup.

Inside a loop, a newly acquired owner can pass through an alternative, a stored provider transition or a helper. Each continuation must settle the owner or return it to a frame that admits it. An incoming retained view grants access while the owner keeps responsibility for finalization. In `add`, each iteration acquires `temp` with `using keep`. The normal path calls `close(temp)?` explicitly. An earlier `return Err(0)` or a refusal from `read(...)?` starts marked cleanup while `temp` is still live. [Loop body](../tests/modules/composition/boxes.vive) · [Iteration cases](../tests/component/test_iteration_local_transitions.py) · [Finalizer order](../tests/component/test_composable_modules.py) · [Earlier owner rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-owner-012)

#### Candidate scope cleanup

The proposed general form `using name := acquire()?;` would select the library's lexical cleanup policy as soon as acquisition succeeds. A move or an explicit consuming operation would remove the pending cleanup for that scope. Refusal to acquire would create no duty. For the implemented spelling, choose [`using keep` or `using replace`](#s-owner-012) and omit the acquisition `?`.

Under the proposal, cleanup follows dependencies. Nested acquisitions normally unwind in reverse order. A library with fallible cleanup must specify how that failure combines with the primary error and whether it consumes custody, returns a retry owner or yields a pending obligation. Those outcomes must fit the enclosing effect and outcome contract. Each library can choose the appropriate error representation.

<a id="s-owner-007"></a>
#### S-OWNER-007 - Consuming a duty tied to a view

The experimental `emit-core-unit` profile lets a private function settle a duty already held by its caller. The function takes one `view root:Root` and one `take duty:Duty`. A checked Core terminal ties that duty to the exact retained view. The Surface module declares both resource types privately without `using`. In this example, `retire` must receive the `Ready` associated with its caller's `Slot`. [Complete source](../tests/operations/retire/candidate.vive)

```vive
module retire;
domain Done = 0..0;
resource Slot;
resource Ready;

close_ready(view slot:Slot, take ready:Ready) -> Result[Done,Done];

retire(view slot:Slot, take ready:Ready) -> Result[Done,Done] {
    return close_ready(slot,ready);
}
```

**Binding the terminal.** The private prototype MUST name both incoming roles exactly once, with `view` and `take` in either order. Its public Core target MUST accept exactly one retained `slice<word>` root and one opaque, non-constructible, non-host-owned nominal anchored directly to that root. It MUST retain the root and consume the duty on both ordinary exits. Each outputless exit requires an explicitly declared singleton numeric payload in the Surface `Result`. In the example, success yields `Ok(0)` and refusal yields `Err(0)`.

The target fixes the closed nominal type arguments, physical types, formal order and anchor identity. The body can rename or reorder its parameters because its declared association uniquely identifies the roles. A different slice over the same range cannot supply the anchor. The profile rejects generic or constrained procedures, alternate or paired roots, projected fields and public pending types. Private units can coexist with ordinary public procedures and imports. Each duty needs its matching terminal, and only the defining module may select the unit for emission. Construction of the duty and access to private provider operations stay with the provider. [Module checks](../tests/component/test_operation_units.py)

**While the duty is live.** The duty has no trap finalizer. The only permitted call is its checked terminal. The body may use literals, copy closed values and compare values whose domains have already been checked. Checked arithmetic and numeric conversions require a settled duty, even for constant operands. A signed literal is a value. A bitwise operation or shift can precede settlement only if lowering needs no refusal edge for it. The duty and its view MUST NOT be copied, reassigned or used as scalars. Branches and loop continuations must agree on custody. An early return or propagation that abandons the duty is rejected.

**After consumption.** Every ordinary return MUST retain the view and discharge the duty. Closed-value operations resume their ordinary domain checks. Since operands are evaluated first, `n + close_ready(slot,ready)?` settles the duty before the addition. A modeled trap at this point retains the view and publishes no output words. The [receiver and rejection cases](../tests/operations/retire/README.md) distinguish terminal success, a consuming refusal, a domain failure after consumption and allocation denial before the duty exists.

`emit-core-unit --entry NAME --core-library FILE --output FILE` generates a private `surface_NAME` with typed root and duty inputs and the closed-value output layout. Provider and reserved-name collisions are errors. The complete graph must pass Core admission. This private entry is separate from `emit-core-export` and the native owning ABI. Its scope ends at synchronous settlement. Split owning outcomes, general pending cleanup, cancellation and OS adapters require their own profiles.

#### Forwarding a checked operation

<a id="s-owner-008"></a>
**S-OWNER-008 - Private whole-operation forwarding.** A private Surface
declaration can call a public operation from a checked `--core-library`
provider and give its caller every resource that survives the call. Each
provider parameter describes a *role* in the frame. Its contract specifies
the exact type, any view it depends on, and whether its slot is live on entry,
success and refusal. Surface derives the private procedure's signature from
those roles.

```vive
module completion;
finish = core.target_first(value:0);
```

Here `finish` supplies the provider's `value` argument locally. The caller
supplies the original word slice, a pending `Read<Both>` and a target receipt
tied to that slice. Both ordinary exits consume the receipt and retain the
same slice. On success the caller receives the backing buffer and a separate
`LateAck` duty. On refusal it recovers the original pending read. Core
transports each live role in its own slot. The [proposed product
representation](../tests/operations/split/README.md) is a separate candidate.

The following rules let the author decide who handles each outstanding duty.

| What the private caller needs | Source form |
| --- | --- |
| Receive the provider's two exits directly | [Forward the operation](#s-owner-008) |
| Process returned words or a buffer before returning | [Write a body for an exit](#s-owner-009) |
| Call another provider operation while preserving the initial outcome | [Nest a call](#s-owner-010) |
| Supply an extra duty on entry or use a handler to select the outer outcome | [Declare a lexical operation](#s-owner-011) |

Other modules cannot import the forwarding module.
The forwarding module MUST contain only private provider forwardings. It
cannot declare types, ordinary bodies or imports. In an ordinary Surface
module, an explicit import named `core` resolves under
[S-MODULE-004](#s-module-004). To select the provider, use `core.NAME` in the
standalone module. The names `core` and `export` are reserved for this form,
and the emitted `surface_NAME` MUST be distinct from every provider procedure.

The provider operation MUST satisfy all of the following conditions.

- The public declaration has a closed signature. Generic or constrained
  procedures and finite families are outside this profile.
- Exactly one `slice<word>` is live on entry and on both ordinary exits. This
  slice is the *root*. Every dependent role MUST name that exact view, even
  when another view has the same type or extent.
- Resource roles are word buffers or opaque ordinary nominal types with all
  type arguments supplied. Each nominal is anchored directly to the root.
  Constructible and host-owned nominals, projected anchors, alternative
  dependencies and paired roots are excluded.
- Every initial `word` role MUST be live on entry and both exits. Supply each
  by name exactly once, using an integer literal in `0..4294967295`. The
  checker rejects unknown names, resource bindings, expressions and Boolean
  literals. This lets the procedure initialize each word before the call
  without a fallible conversion while a duty is live.

`emit-core-unit` creates a private `surface_NAME`. It initializes the bound
words, calls the provider and drops those words on each ordinary exit.
The provider may overwrite a retained word. The remaining roles keep their
provider order, exact types, anchors and entry and exit states. The wrapper
uses existing Core calls and flat slots. It introduces no stored result tag,
closure, allocation, implicit finalizer, wait, cancellation or trap that
could abandon a duty. Destructuring, general bodies, captured resources and
asynchronous adapters are outside the forwarding form.

#### Handling one or both provider exits

<a id="s-owner-009"></a>
**S-OWNER-009 - Private operation continuations.** Add a body after the
provider call to handle success, an `else` body to handle refusal, or both.
An omitted body forwards every live role of that exit. A module with a body
MUST contain exactly one private operation and satisfies the provider and
literal requirements of [S-OWNER-008](#s-owner-008). The final brace ends
the declaration. The explicit `ok`/`err` wrapper used in the syntax study
remains experimental.

```vive
module completion;
finish = core.target_first(value:0) {
  observed := 777;
  exchange(data, 0, observed) else {}
  drop(data);
  return (observed, late);
}
```

On success, `exchange` swaps the first buffered word with `observed`. If
that index is unavailable, `else {}` continues with `observed` still equal
to 777. Either way, the body disposes of `data` and returns the word and
the outstanding `late` duty. If `target_first` itself refuses, the omitted
outer `else` returns the pending read to the caller.

| Action | Requirement and effect |
| --- | --- |
| `name := literal;` | Initialize a private Core word with an integer in `0..4294967295`. Local names MUST be distinct within a branch and MUST NOT shadow provider roles, including hidden literal operands. |
| `exchange(buffer, index, word) else {}` | Both operands MUST be live, with types `buffer<word>` and `word`. The index MUST be an integer literal in `0..4294967295`. The explicit empty refusal block is required. Refusal preserves both operands. |
| `drop(name);` | Dispose of a live word or word buffer. The root and opaque duties have no disposer in this form. |
| `return (roles...);` | Name every remaining live role exactly once, except the root, which stays live implicitly. The list specifies membership. |

An observed word can carry all 64 bits. The body can exchange, drop or
return it. Arithmetic, comparisons, annotations, domain conversions and
stored outcomes are outside this profile. A narrowing guard could trap
while an opaque duty still needs a caller.

Each written body MUST end with a complete return or a
[terminal call](#s-owner-010). An empty body, a spent role, a missing duty
or an action after return is invalid. The checker tracks the entire frame,
including hidden operands and locals. It orders formals by incoming provider
roles first, surviving locals in order of first initialization (success
before refusal), then remaining provider outputs in provider order.
Permuting a return list preserves that order.

When a provider gains a duty, an omitted body forwards it automatically.
A written body must explicitly account for it. Reusing parsed source
requires resolving the provider and lexical bindings again. The
[admission and behavior controls](../tests/operations/composition/ADMISSION.md)
exercise these obligations through the public tools.

#### Nesting calls while preserving the initial outcome

<a id="s-owner-010"></a>
**S-OWNER-010 - Bounded nested operation continuations.** A body from
[S-OWNER-009](#s-owner-009) may end with another checked provider call.
The initial operation selects the outer outcome. Inner calls select the
actions and values that lead to the return on that outcome.

```vive
module settlement;
finish = core.late_ack() {
  recycle() {
    close_ready() both { return (reused:1); }
  } else { return (reused:0); }
}
```

If `late_ack` refuses, its entire refusal frame is forwarded. After it
succeeds, refusal by `recycle` returns **outer success** with `reused:0`.
Successful recycling calls `close_ready` and returns `reused:1` on either
of its exits. The author may use `both { ... }` only when those two
complete live frames are identical. It selects one policy for processing
either exit. The provider can still have different effects on the two paths.

A nested call MUST specify both ordinary continuations, either separately
or with `both`. Each call or return terminates its sequence. Resolve
`NAME` and `core.NAME` statically among the original provider's public
operations. Use `core.` when calling an operation named `drop`, `exchange`
or the private entry's own name.

Write `formal:role` to bind a callee parameter explicitly. Each actual
MUST have the checked type, exact anchor and entry occupancy. The call
retains the original root and derives each exit from the corresponding
provider contract. An omitted resource input requires exactly one matching
live role. If several match, supply the binding explicitly. Word inputs
require explicit bindings. An omitted output uses its formal name if the
slot is compatible and vacant. Each local slot has one fixed type and
cannot be redeclared while occupied. The hidden literal operands of the
initial call are dropped before either body runs. The local-word, exchange
and disposal rules of S-OWNER-009 still apply.

A bare return name accounts for a live role. To publish a named word
field on initial success, use `field:literal` or `field:word`. The compiler
collects field labels before provider elaboration and sorts them by ASCII
spelling. Every success leaf MUST bind that same set exactly once. Labels
MUST NOT shadow provider slots or live roles. Refusal cannot bind success
fields. Once a result has named fields, every returned word needs a label.
Opaque duties remain bare names. Each field occupies its own Core slot.
Reordering bindings preserves the interface, while renaming a field can
change its slot.

All leaves for the same outer outcome MUST have the same complete live
frame. If they differ, `S_TREE_RETURN` reports the earlier return and the
roles unique to each path, including their types and anchors. To reconcile
the paths, discharge a duty through a checked call or transfer it to the
caller. A receipt produced later cannot serve as an earlier input. The
[public-tool and native qualification](../tests/operations/settlement/nested/source/integration/ADMISSION.md)
exercises named outputs, forced exits and incompatible frames. Flat
declarations keep the S-OWNER-009 diagnostics.

#### Bringing a caller-held duty into a terminal handler

<a id="s-owner-011"></a>
**S-OWNER-011 - Lexical incoming roles and terminal handlers.** A header
before `=` can declare additional roles that the caller already holds. Each
path then ends by explicitly selecting an outer outcome or calling a
provider handler whose exits become the outer exits.

```vive
module lexical;
finish(ack:late_ack.notice(slot)) = core.target_first(value:0) {
  late_ack(notice:ack) {
    recycle() { return on_ready(); } else { return on_retired(); }
  } else { return on_late(); }
} else { return on_pending(); }
```

Here `ack:late_ack.notice(slot)` gives `ack` the exact type of the public
operation's incoming `notice` parameter, anchored to `slot`. The caller
must already possess that value. The first operation executed is
`target_first`. On its refusal, `return on_pending();` calls the handler.
If the handler succeeds, `finish` succeeds. If the handler refuses,
`finish` refuses. Any untouched roles accompany both outcomes.

A balanced parameter list immediately followed by `=` selects this grammar.
Each `local:operation.formal(root)` MUST select a non-root incoming formal
anchored to the initial word slice. The local name MUST be distinct from
every other input and every initial role, including hidden words. The header
selects the type and anchor without calling the operation or creating a
receipt. The declaration has one provider and one root. All initial word
arguments take the literal bindings of S-OWNER-008.

The initial call and each nested call MUST have separate success and refusal
bodies. Each block contains exactly one terminal call or return. Explicit
bindings, inferred resource inputs and vacant outputs follow S-OWNER-010.
The allowed terminal forms are as follows.

| Form | How the caller's outcome is selected |
| --- | --- |
| `return handler(...);` | Call the static provider handler. Forward its success as success and its refusal as refusal, together with untouched roles. To invoke a handler named `ok` or `err`, qualify it as `core.ok` or `core.err`. |
| `return ok(roles...);` | Return success with every live non-root role named once. |
| `return err(roles...);` | Return refusal with every live non-root role named once. |

Both outer outcomes MUST be defined. For each outcome, every return MUST
agree on role identities, types, anchors and occupancy. `S_LEX_RETURN`
reports incompatible frames. The author supplies any required settlement
or recovery policy. Return lists specify membership, and new word outputs
follow ASCII field-name order. Renaming a field can change the private ABI.
A terminal handler lowers to an ordinary call followed by two complete
returns. The [lexical qualification](../tests/operations/whole_read/lexical/ADMISSION.md)
covers handler refusal, retained duties, allocation denial and type-correct
wrong-value controls with scripted providers.

#### Inspecting and emitting a private operation

`check`, private authoring context and `emit-core-unit` identify the selected
profile. All context formats, including `source` and `auto`, MUST preserve
the complete ordered roles, types, anchors and both exit sets.

| Profile | Details available to the author |
| --- | --- |
| `private-operation-forwarding` | The bound literals and the provider roles exposed to the caller. |
| `private-operation-continuation` | The authored declaration and the exits forwarded by identity. Source maps locate explicit actions and associate generated forwarding with the declaration. |
| `private-nested-operation-continuation` | The source, bound literals, forwarded exits and `result_fields` in contract order. An empty list means returns specify membership alone. |
| `private-lexical-operation-continuation` | The declaration, header and call locations, resolved bindings, and roles carried across each call. Each emitted instruction has a source origin. |

These are private standalone units. Their public `api` is empty. Imports,
public entry selection, standalone execution, owning host exports and
scalar-body editing are outside their tool interfaces. Core admission is
`not-run` until the emitted graph passes the ordinary Core checker. A
source snapshot detects edits to the authored declaration during checking.
After a provider or compiler change, query the provider again and regenerate
the unit. Previously emitted Core can remain well typed while implementing
an earlier policy.

The checked frame accounts for custody on both ordinary exits. The provider
is responsible for authenticating external events and implementing physical
I/O. Native behavior needs independent validation. The linked receiver
studies cover their named fixtures and builds. General refinement,
concurrency guarantees and whole-agent token efficiency require their own
evidence. [Provider admission](../../core/Vive/Surface/Operations/Provider.lean)
· [Source grammar](../../core/Vive/Surface/Operations/Syntax.lean)
· [Frame elaboration](../../core/Vive/Surface/Operations/Elaborate.lean)

## Access, dependencies and validity

<a id="vc-005"></a>
### VC-005 - Loans refer to actual backing

A loan identifies the storage it borrows (its root), the part it covers (its footprint), its access mode and its lifetime. Several readers may borrow the same part. An edit requires exclusive access to that part for the duration of the loan. For example, a helper may edit a sibling field while a reader holds a reference to the first field. An overlapping edit, transfer or disposal must wait until the reader's last use and the last use of every loan derived from it. Foreign adapters must declare which arguments share backing and which values depend on others. Separate pointers, mappings, descriptors or close tokens can still refer to the same storage.

A scoped child may borrow exclusive access while its parent stays live and suspends conflicting uses of the borrowed part. Children can edit disjoint parts concurrently. The parent regains access once completion and join establish that the children have finished. Keeping a loan in a longer-lived result, container, callback, task or foreign caller requires an admitted dependency on its backing.

#### Returning a loan or storing it in an anchored value

An ordinary logical `fn` MAY omit the origin of a fresh reference, slice or window result if exactly one retained input is compatible. Resolve aliases before selecting that input, using the declaration before generic specialization. Body operations do not influence selection. A `take` input is ineligible.

| Result | Compatible inputs |
| --- | --- |
| Reference or slice | Any reference or slice, regardless of element type |
| Byte window, including a packed layout | Any byte or typed window, with exclusive access if the result is writable |
| Typed window | The exact same typed window, or a byte window with exclusive access if the result is writable |

For a plain read-only `bytes` result, a shared reference or `slice<u8>` may also lend initialized octets. Inference considers these inputs only when no window qualifies. Explicit origins may name both kinds of input. The checker verifies the projection at each return.

A local `bytes` place can name several shared lenders, for example `let part:bytes@src|rows`. Each lender MUST be a retained read-only input or a shared local reference initialized before it lends. Each assignment MUST project a window from one of them. A conditional initializer can infer these names when at least one branch selects stored octets. Intermediate field and slot borrows can end after the projection. Every named lender MUST stay live until the last use of `part`. Naming a local reference in this way does not allow returning a loan into local storage.

A local `T[]` may name incoming shared references or slices. Every
assignment MUST borrow from a declared lender. A fresh conditional can infer
the distinct lenders in source order if all are inputs and an arm
projects a field or indexed element. Assigning a bare `T[]` or `bytes` descriptor
borrows its full range.
Arms with the same element type can infer `T[]` in a fresh binding or
call argument, including nested conditionals. Only the selected arm
evaluates its bounds and produces its slice.

A window MUST name its origin when a retained `edit` input has an unanchored nominal type, because that input may own the allocation. Multiple compatible inputs require an explicit origin or set of alternatives. For example, `fn part(data:bytes, n:word) -> out:bytes` declares `out:bytes@data`. The checked frame and signature query show the resolved origin. The rule applies independently to fresh results on either exit. Physical procedures, foreign providers and method declarations have separate contracts.

All possible origins must stay live until the result's last use. An anchored position names the exact view it depends on. Even two empty descriptors with identical extents and contents have distinct identities if they come from different views.

- `ref<T>@a|b` means the reference may come from either input. When two branches join with a live shared reference or typed slice, Core retains the possible parents from both paths. Every possible parent must be covered by a declared origin before the procedure can return the loan. Keep both inputs live while using the result. [Core loan joins](../../core/spec/SPEC.md#vc-005)
- `Pair@a&b` means the position depends on both exact views in that order. A reference yielded by the position may outlive it while its possible origins remain live.
- `anchored Root via field` requires the enclosed position to derive from the named field of that particular root.

A record or variant with one anchor may hold immutable `bytes`, `ref<T>` and `slice<T>` fields. Every possible origin for each field must derive from the exact shared view named in the aggregate's slot. The anchor itself occupies zero storage. The parent view MUST stay live after construction moves the payloads. To store a loan of the parent's entire byte range, open a second window covering that range and move the window into the aggregate. Unpacking the record or matching the variant returns the original descriptors. An extracted field can outlive the aggregate as long as its backing stays live. Unanchored stored loans and borrowed generic arguments in heap collections are outside this rule. Paired positions are restricted to scopes that retain both views, excluding heap collection elements and freestanding owning-host transport. [Borrowed map fields](../../core/std/map.md) · [Positions in bytes](../../core/spec/SPEC.md#positions-in-immutable-bytes) · [Two-input iterators](../../core/std/borrowed-iteration.md)

Taking the address of an owned field in a local anchored record ties that reference to the local storage. Its lifetime ends with the record. A result declared `@base` can follow a chain of borrowed descriptors to `base`. To recover an existing loan carried in a record or variant, unpack or match the payload and return the loan. [Owned positions and projection](../../core/spec/SPEC.md#positions-tied-to-one-or-two-views)

The durable key-value server uses anchors to enforce two different application rules.

- The wire module validates a UTF-8 key and constructs a request whose key and value borrow the packet. Only the wire module can construct the key. The receiver must finish using the borrowed fields before refilling the packet. [Wire format](../../examples/durable-kv/wire/wire.vive)
- The journal declares `Receipt anchored Store via file`. Its `commit` procedure writes and syncs the file, then packages the sync evidence in a `Receipt@store`. Acknowledgement consumes that receipt against the same store. In the checked client this rules out skipping the sync, changing the revision in between, substituting a different view or acknowledging twice. The proof relates acknowledgement to successful writes and sync on the same file. Persistence depends on the storage provider and filesystem. [Journal](../../examples/durable-kv/journal/journal.vive) · [Journal proof](../../core/tests/integration/foreign_callback/README.md#journal-writes-before-acknowledgement)

#### Lending bytes to a call

A live `buffer<u8>`, `ref<buffer<u8>>` or `slice<u8>` can lend its initialized extent as `bytes`. Of these three, only a directly held exclusive buffer can lend `mutbytes`. A mutable byte view can in turn supply one or more shared inputs to a synchronous call. Pass the whole place or use `data[first,count]` to bound the extent. Bounds and separation must hold before transfer. Shared windows may overlap. A writer needs a range disjoint from every other active loan. On either ordinary exit, the caller regains its original storage and access, including any writes the callee completed before refusal. [Returned loans and byte windows](../../core/spec/SPEC.md#vc-005)

A shared reference to a `buffer<u8>` can also lend a `view<u8>`.
The view covers initialized elements and keeps the buffer borrowed
until its last use.

A shared record reference can lend a visible nested buffer field directly. For example, `p.chunk.payload[first,count]` lends a shared `bytes` window of a `buffer<u8>` without copying the buffer. Omit the bounds to lend all initialized bytes. A `slice<T>` input borrows the live elements of a `buffer<T>` place. In a typed Surface call, `p.rows` or `&p.rows` supplies `p.rows[..]`, with the length read at that argument's position. The temporary slice follows the same rules for simultaneous edits and returned references as the explicit window. Use `p.rows[first,count]` to supply a shorter interval.

An indented logical call can use `scan(data[at,count])?` for a shared
byte input or `shade(edit packet.tags[0,n])?` for an edit. The second
coordinate is a byte count. The caller evaluates both coordinates in
argument order before lending storage. With one index, `data[at]` still
reads one element. Ordinary braced Source calls use `data[first..stop]`
with an exclusive endpoint.

A typed view returned from a projected byte input retains the caller's
byte view. Its offset is relative to the projected region, and its
length counts elements. Two disjoint byte inputs may each lend a
writable typed result in the same scope. An anchored position still
requires the original descriptor. In the byte view library,
`byte_split_mut(edit data, offset)?` returns the prefix and suffix
as two mutable byte loans. An offset beyond the end refuses the call.
Either loan may serve as the parent of another split or typed view.
[Borrow two writable regions](../../core/tests/integration/object_views/README.md#borrow-two-writable-regions)

When a function retains `edit owner:T` and borrows an allocation
inside it, `rows:mutview<E>@owner` ties the result to that owner.
The [Core origin rule](../../core/spec/SPEC.md#vc-005) follows
windows back to the original owner or a nested owning field.
Holding the result prevents the caller from moving or releasing
the owner. [Example and native interface](../../core/design/packages.md#return-views-of-an-owned-region)

With `slice<T>` inputs, `scan(data[0,2], data[2,n])?` lends two
read-only ranges of elements. The parent can be an array, buffer,
compaction cursor, reference to one of these, or another slice.
The caller evaluates the bounds in argument order, opens each range
with `slice.open` and takes the call's refusal branch if any range
is invalid. The slices share the parent's storage and cannot escape
the call.

For a complete, visible record, `a == b` compares corresponding fields
in declaration order. `a != b` negates that result. Both operands MUST
have the same nominal type after applying type arguments and resolving
aliases. Either operand may be a shared reference. Evaluate the left
operand, then the right, once each. A stored record is borrowed for
the comparison. It needs no copy permission.

Comparison descends into visible nested products and stops at the
first unequal field. Each leaf uses its own equality rules. For
example, floating-point fields compare signed zeros as equal and NaNs
as unequal. A mismatch before a signaling NaN skips that comparison
and its exception. Padding plays no part. An opaque field or a leaf
without equality prevents structural comparison.
[Nested record example](../../core/tests/integration/packages/record-client.vive)

In a framed expression, `==` and `!=` compare fixed arrays and slices
by their lengths and corresponding elements. The element types MUST
agree and be integer types. For a type parameter, the comparison infers
an integer requirement checked at each specialization. A fixed array or a shared reference to it
lends its full extent. An existing slice keeps its current interval.
The comparison ends only the loans it opened. A fresh destination of
`slice.open` infers the element type from its parent.
[Core slice equality](../../core/spec/SPEC.md#vc-007)

Byte ranges compare by length and by the value of every byte. Each
operand can be `bytes`, `mutbytes` or a quoted byte literal. The
comparison reads both ranges without consuming either.

For two typed windows, `==` and `!=` require the same unrestricted
integer element type. Each operand may be `view<T>` or `mutview<T>`. The
comparison infers `integer(T)` and `bytePlain(T)` for a type parameter.
It opens shared byte projections of the complete windows and ends
both projections after evaluating `bytes.equal`. Equal lengths and matching
values at all indices yield equality, including for two empty windows.
[Typed windows](../../core/tests/integration/object_views/README.md)

A concrete `u8` array, slice or typed window can also compare with a
byte range or quoted byte literal, in either order. Arrays and slices
of `u8` can likewise compare with a typed `u8` window. Mixed equality
projects the entire sequence into a temporary read-only byte range.
The comparison releases its projections before the next operation.

For an addressed record in an array, buffer or slice, a logical call like
`scan(rows[i].samples, rows[i].samples[first,count])?` borrows the inline
array field directly. Each index is evaluated once per argument. Shared
byte and typed view inputs can also borrow the entire field. To edit
the parent in the same call, first take a snapshot with
`saved = rows[i].samples` and lend `saved`.
[Examples](../../core/tests/integration/object_providers/provider.vive)

`data[..n]` selects the first `n` initialized elements with the same
bounds and loan as `data[0,n]`. The count is an expression evaluated
once after selecting the receiver. A zero count selects an empty window.
A count beyond the initialized length refuses before the callee runs.
[Counted window and effectful count](../../core/tests/integration/source_forms/logical_calls/windows.py)

`data[..]` selects every initialized element. It uses the same bounds,
loan and element type as a window starting at zero with the current
length. For a computed place such as `rows[next()?].items[..]`, the
receiver and index are evaluated once. Use `edit data[..]` for an
exclusive window. These forms work as local bindings and call
arguments, including explicit `invoke` operands.

When a local declaration resolves to `bytes[]`, a list initializes its
immutable row descriptors. For `let parts:bytes[] = [head tail[..n]]`,
each element is evaluated once in source order as `bytes`. A failing
window acquisition takes its refusal edge before later elements run.
Empty lists and repeated sources are valid. The table has a private
frame home and retains all its lenders through the last derived read.
A call can borrow the table during that invocation. The row data may
come from an input, but the list of descriptors is local. Naming an
input as the list's lender or returning a slice of this table fails
the declared-origin check.

A nonempty list whose inferred element is `bytes` or a shared octet
slice or view creates a local `bytes[]` table. With `tail:bytes`,
`parts := ["OK", tail]` borrows two rows. A stored octet array
`data:u8[4]` supplies an array element by value in `copies := [data]`.
To borrow it as a row, use `parts := [data[..]]` or declare the table
type with `parts:bytes[] := [data]`. An empty table needs a declared type.
Transparent aliases of `bytes` and of the table keep the same borrowing
rules. For `rows:bytes[]`, use `rows[i].len`, `rows[i].stride`,
`rows[i][j]` or a packed read such as `rows[i].u32le[0]`. Each
expression checks the row index once and reads through the resulting
descriptor. An invalid row skips the byte index. A failed byte access
preserves edits made while computing either index.
[Ordered reads and refusals](../../core/tests/integration/source_forms/logical_calls/packed.py)

For `rows:bytes[]`, `rows[i][..n]` selects the byte descriptor at `i`
before evaluating `n`. The selection uses the same parent loan and
checked index as `row := rows[i]`. An invalid index propagates failure
before the bounds or later arguments run. The shared window uses the
ordinary fit and refusal rules for `row[..n]`. Reading its length or
indexing a byte checks the window first.

A quoted byte literal has the same read-only properties and window bounds
as a `bytes` place. Its `.len` counts decoded bytes and its `.stride` is 1.
For example, `"é.\0".len` is 4 and `"é.\0"[2..]` selects the last two bytes.
A direct call can pass such a window to a `bytes` parameter. If the
evaluated offset and count exceed the literal’s extent, the call takes
its refusal edge without entering the callee.

A conditional can provide the shared receiver of a window. In
`(if use then data[start..] else rows[i])[..n]`, only the selected
arm runs. It must succeed before `n` is evaluated. Both arms supply
a compatible shared byte view and keep the backing storage borrowed.
An expression call checks the final window after its other arguments.

In a frame, `data[first..stop]` excludes `stop`. Omitting `stop`
uses the immediate receiver's `.len`. The receiver, start and limit
are evaluated once, in that order. A reversed interval refuses even
in a wrapping scope. Its length is `stop - first`. The order check
and conversion of cell coordinates to bytes precede later arguments.
As with `[first,count]`, an invocation checks the final range and
loan separation after evaluating the remaining arguments. An empty
window at the end is valid. For a packed scalar sequence, `.len`
counts complete cells only. Cut `.bytes` to include a partial final
cell. `[0..cut]` preserves the same cut as `[..cut]` for separation,
and ordered literal endpoints give a constant length. A shared symbolic
endpoint alone does not establish disjointness when both starts are nonzero.
The [braced scalar profile](#s-library-013) checks the entire
argument range before evaluating the next argument.

In an indented logical procedure, `part := data[first,count]` binds a
shared region in place. The parent determines its type. Byte views yield
`bytes`, owners and spans yield `span`, typed views yield `view<T>` and
parents accepted by `slice.open` yield `slice<T>`. Use
`part := edit data[first,count]` or an explicit `mutbytes` or
`mutview<T>` destination for exclusive access.
`view<T>` and `mutview<T>` can borrow the same initialized elements
as a typed call. An annotation cannot change the units or reinterpret
a byte view. The parent and bounds are evaluated once in source order.
An invalid range propagates failure through the procedure's cleanup.
[Named windows](../../core/tests/integration/packages/record-client.vive)

For a directly held `buffer<T>`, pass `items` to a `view<T>` input
or `edit items` to an `edit rows:mutview<T>` input. The call borrows
the initialized elements. Every scalar leaf of `T` must admit all bit
patterns. Nested arrays and ordinary `repr C` products can include
padding. Pass `edit items[first,count]` to lend only that range.
Core checks the range before the call. A typed view and an inline
array can lend a range in the same way. Bounds count elements.
The temporary loan cannot escape, and writes completed
before an ordinary refusal remain visible.
[Edit a range of records](../../core/tests/integration/objects/storage.vive)

A logical call can use the same `view<T>` or `mutview<T>` binding
for multiple shared `view<T>` parameters. After evaluating the
arguments, the caller opens a full shared window for each additional
reader. The window can anchor a result that borrows the parent.
Opening the window precedes the transfer of any owners to the callee.
This rule grants no exclusive access. An explicit `invoke` still
requires distinct typed view slots.
[Example with a returned row](../../core/tests/integration/object_views/access.vive)

A reader that takes `view<T>` can also accept a whole `slice<T>` when
the scalar `T` admits every bit pattern. The call infers `T` from the
slice and lends its current range or the named subrange. The temporary view cannot supply `mutview<T>` or anchor a
result on either exit.
[Read a slice through a generic view](../../core/tests/integration/object_views/access.vive)

A synchronous call can borrow `array<T,N>` as a `slice<T>`. For
`view<T>` or `mutview<T>`, a C product lends one element, an array
lends its elements and a buffer lends its initialized elements. Every
scalar leaf must admit every bit pattern. A generic view of an array
infers the immediate element type, including through a type alias.
Specify `array<T,N>` as the element type to lend the whole array as
one object. A field reached through a shared reference remains read-only.
For `array<u8,N>`, byte formals can take the array or a checked
window. In `mark(edit packet.data, edit packet.tags, i)?` the two edits
borrow distinct fields of one record. Refusal preserves any completed
writes. A borrowed result cannot outlive this temporary view.
[Core call rules](../../core/spec/SPEC.md#vc-005)

For example, `change(data[0,1],data[1,size],x)` lends the first byte for reading and the following `size` bytes for writing. The example starts with `abcd`. With `size = 4`, the second window exceeds the buffer, so the call refuses before `change` runs and the middle bytes still read `bc`. With `size = 1`, both windows fit. The callee writes `e` and then refuses on a second write past the end of its window. The caller now reads `ec`. [Checked octet loans](../../core/std/tests/byte_buffer/main.vive) · [Expected observations](../../core/std/tests/byte_buffer/check.py)

Core also admits a whole mutable parent alongside `view[offset,0]` in either argument order. The literal count proves the window empty. A count supplied in a word requires its own evidence even when its runtime value is zero. An offset equal to the parent length is valid. A larger offset takes the refusal exit before the callee runs. [Core byte windows](../../core/spec/SPEC.md#vc-005)

A Core provider may lend a read-only byte range to a private C leaf for one synchronous call, subject to a host grant for the declaring Core module. A frontend using that facility must preserve the exact view and its lifetime through both ordinary exits. A typed Core provider may also supply a quoted byte sequence to a synchronous read-only parameter, for example to keep a fixed pattern in the provider's source. The Surface scalar-0 external binding transports words and has its own argument grammar. [Core foreign byte inputs](../../core/spec/SPEC.md#foreign-byte-inputs) · [Core quoted byte arguments](../../core/spec/SPEC.md#quoted-byte-arguments)

#### Reading rows and advancing cursors

Logical frame procedures can use the byte-plane and cursor libraries directly. A plane checks the signed pitch between rows and distinguishes the logical bytes of a row from its readable padding. A cursor maintains the unread byte or bit interval of its input. Its declared `@data` descriptor must accompany it across calls.

For example, `invoke bit_cursor_open_be data 3 27 cursor ?` opens the half-open bit interval `[3,27)`, counting from the high bit of each byte. A 25-bit read refuses because the interval contains 24 bits. All 24 remain available, so the caller can read 11 bits from the front and the remaining 13 from the back. [Core row and cursor contracts](../../core/spec/SPEC.md#bounded-byte-positions) · [Framed parsing example](../../core/bench/bit-reader/cursor.vive) · [Vorbis setup parsing](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/vorbis/parser.vive)

#### Borrowing map entries and moving them out

An `Iter<K,V>` borrows a shared map view. Each step lends the original key and value. A caller can advance the iterator while retaining an earlier result because each result borrows the map. A `Drain<K,V>` takes the map and transfers ownership of one entry at each step. Finishing an empty drain returns the backing. A refused finish leaves the caller holding the drain. Closing early disposes of remaining entries when their types permit disposal. [Map iteration and draining](../../core/std/map.md)

An index or capacity supplied to a storage operation is read-only unless its place also serves as a destination. Reserving a buffer changes its backing. Moving a resident between sparse slots can change both stores. The numeric selectors retain their original values in either case.

#### Calling Core storage procedures

The following contracts apply when a frontend or provider uses the named Core operation. The scalar-0 connector retains its scalar call grammar. Direct Surface S0 operations for buffer contraction and splitting mutable children remain outside the admitted profile.

| Core operation | Check before entering the operation | What the caller regains |
| --- | --- | --- |
| `buffer.shrink_to` | The caller must own the initialized buffer exclusively and end resident loans because the backing can move. | Every initialized element on either ordinary exit, with the old backing on refusal. Surface's private forwarding of an entire operation checks the supplied provider's roles and exits. [Buffer contraction](../../core/spec/SPEC.md#buffer-contraction) |
| `split.call` | Supply the root, cut and ordinary operands in one call. The cut must fit the initialized extent. | The same owner on either ordinary exit. An invalid cut refuses before callback entry. Forwarding must preserve the two disjoint child roles. [Core spelling and exit rules](../../core/spec/SPEC.md#two-mutable-children-of-one-buffer) · [Forwarded client](../../core/bench/typed-slice-loans/lexical/forward_pair.vive) |
| `ranges.call` | Supply four endpoints relative to one parent. The callee receives two checked, disjoint half-open ranges in request order. | The original parent on either ordinary exit. This instruction belongs to the Core storage interface. [Admission and examples](../../core/spec/SPEC.md#validity-and-references) |
| `edit.call` | The index is relative to a mutable child or typed `mutview<T>`, or absolute in `slots<T>` or a fixed array. A vacancy, malformed view element or out-of-range index refuses before the handler runs. | The owner regains the element left by the handler on either ordinary exit. A failed selection drops the inputs consumed on refusal in reverse parameter order. The handler cannot publish fresh values on refusal. [Resident edits](../../core/spec/SPEC.md#two-mutable-children-of-one-buffer) · [Child bounds and refusal](../../core/spec/examples/storage-resident-edit.vive) |

In [owned_hash_map](../../core/std/owned_hash_map.vive), `invoke map_edit table key state args found ?` succeeds with `found = 0` on a miss without calling the handler. On a hit, the `map_edit_value<A,S,V>` binding receives the value, state and arguments in that order. Bind the policy in the module that defines the argument type `A`. Success returns `found = 1`. Refusal propagates without a result. On either handler exit, edits to the stored value, state and arguments remain visible. [Map example](../../core/tests/integration/objects/storage.vive)

For a typed mutable view, `edit.call(update_sample, rows, i, visits, mode)` passes a checked row snapshot and the caller’s state. Success and ordinary refusal write its updated fields back and preserve padding. A fault skips the row writeback. [Example](../../core/tests/integration/object_views/README.md)

`edit.call` can edit a resident of a fixed `array<T,N>` or an exclusive array field when `T` supports `copy` and `forget`. An index at least `N` refuses before invoking the handler. The handler retains the resident and its live inputs on either ordinary exit. Only success publishes fresh results. The checked worker exchanges the updated value back into the same cell. An eligible native worker lends the cell directly.

With `edit.call` the handler, container and index precede the handler’s remaining places. `..` fills one contiguous sequence of those places by parameter name. An explicit output can rename a result. In `edit.call replace_at holder 0 .. previous ?`, the handler edits cell zero, receives the caller’s `index` and `value`, and binds its `old` result to `previous`. A logical procedure can infer the fresh result type from a generic handler and the resident. [Editor example](../../core/tests/integration/objects/storage.vive)

`buffer.repeat dst count seed ?` initializes a vacant `buffer<T>` with `count` copies of a live, copyable `T`. Success sets both length and capacity to `count`. A zero count creates an empty buffer. Refusal leaves the destination vacant. Both exits preserve the count and seed, including floating-point bits. Named success and refusal edges are available.

A split callback may open a shared read view of a child and pass it to a synchronous helper. The view borrows the backing buffer. End the view and its derived references before a conflicting write. A provider can swap two residents at indices relative to the same child. If either index is invalid, the swap refuses before moving either resident. Completed exchanges and swaps survive a later refusal. A callback may split one child again with a cut relative to that child's start. Both descendant loans stay inside the callback. [Nested split](../../core/spec/examples/storage-nested-split.vive)

A synchronous resident handler can visit the first, last or indexed element of a child, or visit its elements in either direction. Returning a mutable element reference or storing one between visits requires a separate Surface admission rule.

<a id="s-loan-001"></a>
<a id="s-loan-002"></a>
<a id="s-loan-003"></a>
<a id="s-loan-004"></a>
<a id="s-loan-005"></a>
<a id="s-loan-006"></a>
<a id="s-loan-007"></a>
#### S-LOAN-001 through S-LOAN-007 - Borrowing a resident for a match arm

A registered producer can lend an element or iterator in the success arm of a direct match. Its declared result origin identifies the retained parent reference. The binder in the arm stays tied to that lexical binding, even if a nested declaration shadows the parent's name. Refusal creates no resident. The loan prevents editing or taking the parent. Other owners can still be transferred, acquired with a cleanup marker or returned if their duties permit it.

| Borrowed resident | Operations while the arm is live |
| --- | --- |
| A private word cell | Read its `.value` in a numeric context or name the domain at the read. [Checked projections](#s-library-018) A query can use its own call-scoped numeric snapshot. A public wrapper can return the copy and keep the resident type and provider private. |
| An anchored iterator such as [`std.deque.Iter`](#s-library-030) | Call a registered operation with the same live parent binding. The operation can edit the local iterator and publish a copied word. The iterator has no `.value` projection. |

Both kinds of handle are local to the arm. The checker rejects copying, storing or returning the handle. For an anchored iterator, each producer MUST name a checked provider target that lends the exact instantiated Core type from the designated parent reference. Producers of the same Surface role MUST agree on the Core type and its arguments, the Surface parent type and the parent's parameter position. Matching physical layouts alone cannot satisfy these conditions.

**Passing an iterator to a helper.** In `step(view q:d.Deque, edit it:d.Iter@q)`, `@q` identifies the parent. The parent parameter can precede or follow the iterator. The checker infers it when exactly one view parameter has the required parent type. With two possible parents, name the intended one explicitly. Each call checks the actual binding, including calls made through another helper. Several distinct iterators can share a parent. A helper can advance an `edit` iterator. A `view` iterator can be passed only with shared access. Both modes retain the iterator on success and refusal. [Deque helpers](../tests/modules/composition/deque_helpers.vive)

Resolved origins appear in the Surface API and its fingerprint. A package publishes the parent resource for each public iterator and the resolved parent of each iterator parameter. In a separate `implements` body, parameter positions preserve the association across renaming. A public forwarder inherits the origin. A client may acquire an iterator from one package and lend it within the match arm to a helper in another. The same lifetime applies across separately compiled archives. [Source and archive examples](../../core/tests/integration/packages/oracle_owners.py)

**Ending the loan.** Release the resident and any parent reference opened by its arm. A borrowed input or an outer arm keeps its own reference. [Nested match and loop exits](../tests/modules/composition/resident.vive)

| Exit from the arm | Order of operations |
| --- | --- |
| `break` or `continue` | Close the loans opened since entry to the target loop. Loans enclosing that loop stay live. |
| `return` | Evaluate the result, snapshot and check any copyable values, close lexical loans in reverse order, then publish the result. |
| `?` propagates an error | Close lexical loans, then apply the [marked-owner policies](#s-owner-012). Unmarked duties require explicit settlement or transfer. |
| Modeled trap | Unwind lexical loans, then settle the owners still live at the failing instruction. |

[Earlier loan rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-loan-001)

<a id="vc-006"></a>
### VC-006 - Liveness is not validity

Liveness asks whether the backing still exists. Validity asks whether the fact the caller relies on still holds. Advancing a cursor can invalidate a row view even while the cursor stays open. Resizing storage, resetting an arena or changing a generation can invalidate a witness. The checker must track which operations invalidate each fact. Generation-checked keys identify their issuer and generation. A finite key space needs an exhaustion policy because permanent rejection of stale keys limits reuse.

The checker can preserve a fact across a helper call when the checked body establishes it on the relevant exit. For example, `insert_or_default` starts with an empty sparse table. Its helper inspects the table through a joined worker and attempts an insertion. Every refusal path preserves the original table, so the caller can still insert the default into the known vacant slot. A write before refusal invalidates that inference, including with a warm package cache. Package admission uses bodies in the same unit. Optional optimization summaries from other units carry no additional typing authority. [Insertion with a fallback](../../core/tests/integration/typed_modules/frame.vive) · [Core validity models](../../core/spec/SPEC.md#vc-006)

## Records, sums and generic code

<a id="vc-007"></a>
### VC-007 - Values compose their duties

A record contains all its fields at once. A sum contains the fields of one selected case. If a field owns a resource, whoever holds the aggregate is responsible for that resource. Destructuring transfers the active fields to the caller. Cleanup settles owning fields in reverse declaration order, including any temporaries acquired while building a partial value. The active fields also determine which backing storage must stay live. [Ownership and finalization](#vc-004) · [Loan origins](#vc-005) · [Nested owning products](#s-record-012)

#### Declaring and matching aggregates

In a typed procedure, write `record` for a product and `variant` for a choice of cases. The store example declares an item with a revision and a generic payload. A change either supplies a replacement item or requests deletion. [Typed store](../../core/tests/integration/typed_modules/store.vive)

```vive
pub record Item<T> {
  revision:word;
  payload:T;
}

pub variant Change<T> {
  Set(item:Item<T>),
  Delete
}
```

Supply each field once in declaration order. Here `Item<owner>` carries one owner in its payload. In the store's `round_trip` procedure, `Set(move item)` takes the entire item. Matching `event` transfers the item to `replacement` in the `Set` arm. The `Delete` arm has no payload to transfer.

```vive
let event:Change<owner>;
event = Set(move item);
match event {
  Set(replacement) => { item = move replacement; }
  Delete => { goto no_value; }
}
```

A match must cover every case exactly once. Matching through a shared reference lends the selected fields. An anchored field inherits the variant's view. Only the defining module can construct an anchored alternative or open an anchored record's private representation. Callers can inspect a public variant's cases. The store's `search` procedure returns `Search<T>@map`, so the `Found` payload depends on the same map view as the search result. [Anchored search and lookup](../../core/tests/integration/typed_modules/store.vive)

In a typed procedure, `Tag(..)` binds the case's fields by their declared
names. One `..` can also fill the positions between explicit names, as
in `Tag(first, .., last)`. These bindings are local to the arm and follow
the same transfer or loan rules as an explicit list. A case with no
fields uses the bare tag.

In an indented logical procedure, `static for` can produce match
arms. Written and generated arms form one ordered list. Each arm
binds its own payload names. A variant match must cover the entire
declaration after expansion. An integer or byte statement may omit
the final default arm. [Generated arms](../../core/tests/integration/packages/queue/jobs.vive)

A record or variant can request `derive copy forget`. The checker derives each permission from the fields or case payloads. `mobile` requests permission to transfer the value to a worker. A type alias preserves its target's identity and permissions. If its body selects a type argument, record construction, field access and indexing use that argument. For example, given `type Id<T> = T`, `Id<view<u8>>` lends the same elements as `view<u8>`. Wrapping an opaque record in `Id` does not expose its private fields. Only the defining module can construct a private representation, and an opaque owner retains that module's authority inside aggregates generated elsewhere. Public results and owning products must expose public types throughout their fields and cases, including in a standalone file. Native transport of an owner requires a separate export contract. [Core value duties](../../core/spec/SPEC.md#vc-007) · [Host admission](#vc-013)

#### Records and outcomes in value functions

The value-function syntax uses `record Pair[T]` and `sum Selected { Found(Count), Missing }`. Records and named sums may contain scalars, records, named sums, Results and finalized resources. Their by-value type graph must be acyclic. `Result[A,E]` takes two type names. To nest outcomes, use a named aggregate for the inner payload. The value grammar excludes the direct spelling `Result[Result[...],...]`. [Record and sum example](examples/records.vive) · [Record bindings](#s-record-001) · [Compound outcomes](#s-outcome-008)

A copyable alternative uses a tag followed by its active payload. Unused words up to the largest payload are zero, recursively. A named alternative supplied by a Core provider occupies a typed Core place. Its active payload determines its duties. A provider can expose case inspection while keeping construction private. A caller can read a copyable stored value repeatedly. Matching an owning stored value consumes it through Core's checked case transfer. Ordinary scalar exports retain their checked scalar contracts.

#### Generic arguments and interfaces

Typed procedures infer type arguments from the actual places when those types determine one consistent tuple. A vacant output with a declared type can supply a constraint. A parameter absent from every formal needs an explicit argument. Supply the complete tuple with `<...>` for a typed procedure or `[...]` for a value-function scheme. Unresolved or conflicting arguments prevent selection. A frontend emitting a Core storage call may omit its type list under the same condition on actual slots. [Core call requirements](../../core/spec/SPEC.md#vc-007)

An `interface` declares callable contracts. An `impl` supplies one coherent implementation for the interface and receiver type. Call a qualified member with a closed argument and type context. The selected implementation must preserve parameter modes, effects and outcomes. S0 resolves members without global instance search. Its grammar excludes user-defined operator overloading, higher-kinded inference and polymorphic recursion. The backend may share compatible bodies or specialize them within its budget while preserving the declared semantics and ownership. S0 includes named functions, structured spawned bodies and the specified closure forms. User macros, generators and reflective evaluation require language extensions. [Interface dispatch and closures](#vc-012)

#### Inline arrays, stable cells and indexed storage

| Storage | Access and transfer |
| --- | --- |
| `array<T,N>` | Holds exactly `N` initialized elements inline, where `N` is a positive constant. Pack and unpack transfer elements in index order. Lend one element or a bounded slice, exchange an element with a live place, or fill the array with copies of one value. Copying, forgetting, disposal and transfer to a worker each require the corresponding permission on `T`. |
| `cell<T>` | Owns one initialized value at a stable address. `cell.new dst item ?` moves the item into a fresh allocation on success. Allocation refusal leaves `item` live and `dst` vacant. `cell.borrow view src ?` lends a reference rooted in the cell or its incoming shared reference. `cell.take src dst` moves the value to `dst`, consumes the cell and frees its storage. |
| `slots<T>` | `slots.exchange_field table index field item ?` exchanges one field of an occupied product with a separate live item of the same type. It requires exclusive access to the table and permission to open the product. If the slot is vacant, both operands keep their values. Success preserves occupancy, the backing address and every other field. |

Indexing an array, buffer or slice reads a copy. Assignment such as `block.samples[index] = value;` requires exclusive access and permission to forget the displaced element. Use exchange to recover the old value. A live loan prevents relocation of its resident. A successful storage resize preserves retained residents, and refusal leaves the original storage available. Growth, movement, compaction and disposal each follow the selected operation's contract on both exits. [Core storage operations](../../core/spec/SPEC.md#vc-007)

Use `&items[i]` to borrow a live element of an array, buffer or slice as
`ref<T>`. A nested path such as `&rows[i].samples[j]` checks each index
once in order. An invalid index refuses before evaluating the next one.
The reference can be passed directly, bound to a local, or returned with
its declared origin. With `places: word`, write `row = &rows[i]` for a new
inferred place or `let row:ref<T> = &rows[i]` for a scoped local. Byte views,
typed object views and `slice<bytes>` do not supply element references. [Borrowed packet](../../core/tests/integration/objects/packets.vive)

A cell can be neither copied nor forgotten. A live loan prevents taking or dropping it. Disposal and worker transfer require the corresponding permission on `T`. A box wraps a cell, so moving the box descriptor preserves the address of its value. [Box operations](../../core/std/box.vive)

A lending iterator keeps the collection borrowed. Each yielded reference retains its declared backing independently of the cursor. A consuming iterator transfers each extracted entry to the caller and owns the remaining entries. [Borrowed iteration](../../core/std/borrowed-iteration.md) · [Owning collections](../../core/std/owned-collections.md) · [Generic maps](../../core/std/map.md) · [Linked lists](../../core/std/linked-list.md) · [B-trees](../../core/std/btree.md)

#### C object layout and borrowed views

On a public product, `repr C` fixes the C object layout in declaration order. Fields can be fixed scalars, inline arrays or other C products. `align N` requests a power-of-two minimum alignment. Generated C checks the size, alignment and each field offset. Buffers and sparse stores preserve resident alignment through growth. [Objects and alignment](../../core/tests/integration/objects/README.md)

A generic parameter used in an object field, typed view or scoped callback argument must satisfy `cObject`. Substitution propagates the requirement through fields and calls. Unused parameters and opaque callback contexts impose no such requirement. The closed object resident must satisfy the public layout rules, which exclude private products, owners and borrowed descriptors.

`view<T>` and `mutview<T>` borrow a region with the object layout of `T`. Opening a view checks the byte offset and element count. For a nonempty view it also checks the resulting address's alignment. A mutable view suspends access through the parent. Reading checks the index and validates restricted integers and booleans, including in nested fields. Writing preserves padding. Native access copies bytes through typed temporaries in native byte order. Reference models aligned bases and little-endian storage. [Object views and native callers](../../core/tests/integration/object_views/README.md)

A live `mutview<T>` can lend a shared `view<T>` of the same element type to a call. A fresh destination requires the exact result type. `view.project` can also expose the selected field as `bytes` or `mutbytes` in native object order. The selected object, including nested arrays and records, must have zero padding and admit every bit pattern. The source element is checked in full, including restricted siblings. A mutable byte loan requires a mutable source and retains the original parent.

`view.open` can expose the bytes of several elements when the entire
element type satisfies those representation rules. Start and count are
in elements of the parent. The result length is in bytes. Use
[`view_bytes` and `view_bytes_mut`](../../core/std/primitives.md#work-with-strided-rows)
to borrow the whole region. A returned byte view retains its typed origin.
The inferred `bytePlain` requirement follows the complete element type
through generic calls. For example, a C record containing `T` and `u32`
has no padding if `T` is `u32`. If `T` is `u8`, a caller that exposes
that record as bytes is rejected.

#### Keeping a host allocation alive

A private declaration such as `private record Pin dispose c unpin key:word`
calls a C function on disposal. Write `dispose via unpin` to call a
Vive procedure in a native package. It takes the current field values
as input words, returns no values and must complete cleanup even if
it refuses. If the worker needs default floating-point controls, cleanup
supplies them. Both exits restore the caller’s controls and retain accrued
exception flags. Only reached native dependencies need grants.

Write `dispose clobbers_fp c unpin` or `dispose clobbers_fp via unpin`
when later host operations must see control changes from the release.
The fields of one owner share the changes until the whole drop finishes.
A caller that requires deterministic controls then recovers its controls.
A worker doing deterministic arithmetic always restores its caller’s
controls. A callback borrowing controls cannot release an effectful owner.

A pin can be a field of an
ordinary record or a resident of an owning collection. Moving it
transfers the release obligation. Dropping the containing value, including
during fault cleanup, releases the live pin. Only the declaring module
can pack or unpack a pin. Field edits keep the pin live for disposal
with its current words, even on a fault. Explicit unpacking lets that
module return the obligation to the host. A borrowed view into the
allocation still needs its own lender. [Requirements and C signature](../../core/spec/SPEC.md#vc-001)
· [Worked example](../../core/design/packages.md#retain-a-host-owner)

#### Choosing a C allocator

Write `allocator c pool_alloc pool_free` after a product's representation and alignment. The symbols must be distinct C identifiers. The pair applies when an instance of that product is the direct resident of a buffer, sparse store, compactor or cell, including the cell in a box. An enclosing inline product inherits its fields' alignment and selects its own allocation policy. Erased descriptors, compiled workers and C state retained across calls carry the resident's allocation and release policy.

| Provider function | Contract |
| --- | --- |
| `void *pool_alloc(size_t bytes, size_t alignment)` | Return fresh aligned memory or null. The size can include sparse membership bytes, so the alignment need not divide the size. A refused resize preserves occupancy, values and capacity. |
| `void pool_free(void *data)` | Receive the original non-null pointer after initialized residents have moved or been disposed of. |

Both functions must preserve the floating-point environment, return without unwinding and support concurrent calls from workers. The declaring module's grant follows reachable storage across packages. Reference uses its logical allocator. [Allocation examples](../../core/tests/integration/allocators/README.md)

#### Calling a generic Core provider

The Core declaration interface reports a procedure's inferred requirements for keys, ordering, disposal, worker transfer and static calls. The scalar-0 connector submits concrete calls to Core through its existing annotations and calling conventions. Explicit Surface syntax for these generic requirements is a separate language decision. [Checked declarations](../../core/design/checked-declarations.md)

Core can bind a generic implementation to a nominal receiver and override particular type tuples. Its helpers infer ordinary arguments and select the bound procedure at compile time. A declaration query reports the methods the client must supply for a fixed receiver. If an exact override can change those duties, the query identifies the callable application for Core to check after specialization. A private forwarding helper can change while the public obligation stays fixed. Core checks the selected implementation and resource settlement across prebuilt packages. A provider can use checked `Ordering` internally and expose a scalar result. Declaration and binding of these Core policy methods belong to Core. [Static procedure bindings](../../core/spec/SPEC.md#static-procedure-bindings)

A conditional `dispose` duty includes an `ifFault` application. Surface's declaration reader preserves the procedure and type arguments. Core checks whether the selected callback can fault while a resident is live. A specialization whose reachable choices cannot fault discharges that conditional duty through forwarding. [Expected declarations](../../core/bench/static-methods/conditional-duties.json)

Each operation exposed to a Surface caller needs a qualified provider binding. The provider can use the following operations internally. Its public binding determines the available text, callback, collection and borrowed-result interfaces, and the scalar-0 host ABI.

| Core operation | Contract inside the provider |
| --- | --- |
| Sort a mutable child or select a rank | Use the declared element order. Each owning payload moves with its resident. [Slice ordering](../../core/std/slice_natural_order.vive) |
| Order a slice by cached keys | Dispose of keys or settle them explicitly before moving residents. Refusal during projection, scratch allocation or settlement preserves the original child order. [Cached-key calls](../../core/spec/SPEC.md#static-procedure-bindings) |
| Inspect or deduplicate a vector | Inspect through a shared reference. Deduplicate adjacent elements with a mutable predicate or projected key. For shared comparison, lend both current residents and settle discarded owners explicitly. Core checks custody and callback refusal. [Vector operations](../../core/bench/vector-dedup-by/README.md#direct-callbacks) |
| Convert or edit text | Use UTF-16 conversion and checked UTF-8 edits. [Text operations](../../core/std/coverage/TEXT.md) |
| Create a map or set with zero reserve | Start with empty backing. Later reservation or insertion can allocate or refuse. Requalify observable capacity, allocation and refusal histories for the concrete provider. [Collection operations](../../core/std/coverage/README.md) |
| Copy overlapping elements in an exclusive buffer | Check both extents before writing. Copy the original source bits, including `word`, `f32` and `f64` residents. The operation requires an element type that permits copying and forgetting. [Overlapping copies](../../core/spec/SPEC.md#scalar-buffer-copy) |
| Take a floating-point square root | Write `sqrt(x)` in a logical procedure or `fp.sqrt dst src` in Core. The input and result have the same precision. The scalar-0 expression grammar has no automatic lowering for this operation. [Core arithmetic](../../core/spec/SPEC.md#vc-007) |

#### Word vectors and deques

These Surface operations retain the edited owner on both ordinary exits and return `Done(0)` on success or `Refused(0)` on refusal.

| Public operation | Behavior on success |
| --- | --- |
| `std.vector.dedup(edit vec:Vector)` | Keep the first word of each adjacent equal run in order, without allocating. For example, `[4,4,9,4]` becomes `[4,9,4]`. |
| `std.vector.resize(edit vec:Vector,target:Count,value:Value)` | Append copies of `value` up to `target`, or truncate the suffix and keep the prefix. |
| `std.deque.resize(edit deq:Deque,target:Count,value:Value)` | Append copies in logical ring order, or truncate the logical suffix. |

Resizing to the live length does nothing. Growth reserves the complete additional length before appending. A refused reservation preserves the original contents. Both resize operations use a reusable scalar fill value without a callback or an ownership transfer. Growth and truncation follow their respective capacity policies. The Core provider replay covers wrapped growth and allocation refusal at the provider boundary. [Word-resize replay](../../core/bench/sequence-resize/README.md#component-cost)

#### Word hash-set facade

The `std.hashset` module binds ten operations to the checked word-set provider. `Set` is an opaque owner whose finalizer is `release`. `Count`, `Key` and `Value` are distinct full-word domains. `Found` and `Inserted` each contain 0 and 1. `Done`, `Empty` and `Refused` are distinct domains whose sole value is zero. [Surface declarations](../std/hashset.vive) · [Core provider](../../core/std/owned_hash_set.vive)

| Public operation | Result type | Behavior |
| --- | --- | --- |
| `init(reserve:Count)` | `Result[Set,Refused]` | Create an owner on success. |
| `len(view set:Set)` | `Result[Count,Refused]` | Count resident keys. |
| `capacity(view set:Set)` | `Result[Count,Refused]` | Count usable dense slots. |
| `contains(edit set:Set,query:Key)` | `Result[Found,Refused]` | Return 1 for a present key and 0 for an absent key. |
| `insert(edit set:Set,item:Key)` | `Result[Inserted,Refused]` | Return 1 for a new key. For a duplicate, keep the resident and return 0. |
| `remove(edit set:Set,query:Key)` | `Result[Empty,Refused]` | Discard the resident and return `Ok(Empty(0))`. Refuse an absent key. |
| `take_item(edit set:Set,query:Key)` | `Result[Value,Refused]` | Remove and return the stored word. Refuse an absent key. |
| `clear(edit set:Set)` | `Result[Done,Refused]` | Remove all residents and retain storage for reuse. |
| `reserve(edit set:Set,additional:Count)` | `Result[Done,Refused]` | Reserve room for the live length plus `additional`. Refusal preserves the set. |
| `release(take set:Set)` | `Result[Done,Done]` | Consume the set and release its backing. |

Every `edit` call retains the set on both ordinary exits. On insertion refusal, Core's item slot stays private. The Surface error payload is `Refused(0)`, and the caller can reuse its scalar key. Clearing and removal preserve dense capacity. Generic cursors, filtering and set algebra belong to the Core provider's interface.

The independent Surface histories exercise membership, removal, clearing, reuse and growth. The Linux replay observes both backing allocations and selected denials during initialization, reservation and insertion growth at the recorded capacities. [Surface histories](../tests/stdlib/hashset/QUALIFIED.md) · [Linux allocation replay](../tests/stdlib/HASH-NATIVE.md#results)

## Tasks, observations and results

<a id="vc-008"></a>
### VC-008 - Scopes own child work

The parent keeps borrowed storage live until every started worker has joined. Writes before launch happen before the workers start. Each worker's writes happen before the parent continues after the join. The way the parent receives the results depends on the form of the call.

| What the caller needs | Form | What comes back |
| --- | --- | --- |
| Two procedure calls, each with its own success and refusal places | [`parallel` in a logical `fn`](#join-two-procedures) | A continuation with the live places from each worker, or both incoming frames if launch fails |
| Copyable results in a value function | [`scope`, `spawn` and `await`](#s-task-001) | A typed observation for each child, consumed inside the scope |
| Two jobs that can request cancellation | [`task_pair`](#run-jobs-with-cancellation) | A `TaskResult` for each job, or the original jobs if launch fails |
| A buffer of independent jobs | [`task_group`](#run-jobs-with-cancellation) | The unstarted jobs and results indexed by the original positions of the started jobs |

#### Join two procedures

Use `match parallel left(inputs) | right(inputs)` to bind both workers' exits. Prepare the left call, then the right. The workers join before the selected arm runs. Give each pair of ordinary exits and `unstarted` its own arm, in any order. Bind results just as in [a single call](#bind-the-two-exits-of-a-call).

In the [two-job example](../../core/std/tests/sync/results.vive), the parent calls `arm(move a, left) | arm(move b, right)`. Each job becomes either an `Accepted` or a `Rejected` resource.

| Pattern | Owners available in the arm |
| --- | --- |
| `ok(w), ok(v)` | `w:Accepted`, `v:Accepted` |
| `ok(w), err(f)` | `w:Accepted`, `f:Rejected` |
| `err(e), ok(v)` | `e:Rejected`, `v:Accepted` |
| `err(e), err(f)` | `e:Rejected`, `f:Rejected` |
| `unstarted` | `a:Job`, `b:Job` |

A refused launch leaves both named inputs in the caller's custody and disposes of computed owner temporaries. Edits during preparation remain visible. Once either worker starts, a fault cannot select `unstarted`.

For explicit frame destinations, `invoke parallel left(frame) | right(frame) -> both, first, second, neither, refused` uses the table's row order. A two-label continuation, `if try`, `?`, `else` or `either` can group outcomes if the continuation accounts for the live places on every incoming path. Workers can recurse and can be lexical functions.

A total `fork` has no ordinary unstarted continuation. The Reference interpreter runs both workers of a total fork even when its launch policy would refuse a fallible `parallel`. For native total forks, serial fallback requires both workers to be isolated. [Core worker admission and launch behavior](../../core/spec/SPEC.md#vc-008)

#### Pass values and loans to workers

- **Copy a scalar.** Each scalar read or by-value argument gets its own physical capture slot, including repeated names and literals. This applies even when the worker is certified read-only. Core scalars include booleans, octets, words, fixed or refined integers, `f32` and `f64`.
- **Copy a value.** When an aggregate passed as `val` permits `copy` and `forget`, the parent snapshots it before preparing the next worker. The sibling can edit the original. In [`snapshot_point(4)`](../../core/std/tests/sync/results.vive), the first worker reads 4. Preparing the second call increments the original to 5, and the second worker adds 5 to it. The joined result is 410. A refused launch returns 5. An aggregate without `forget` still requires distinct slots.
- **Lend a view.** The parent may lend live word spans, byte views, shared references and slices through the join. Overlapping readers are allowed. For example, two local references can borrow the same shareable record, or a helper can read a slice and an element of the same vector. Neither worker may edit or take the shared place. Both loans can end on the unstarted path. A writable byte range must be disjoint from the other arm's accesses. [Two readers of one record](../../core/std/tests/sync/results.vive)
- **Move an owner.** Each transfer needs its own argument slot and a mobile value. A closure can move when all its captures are mobile. Captured places undergo the same checks as explicit arguments. [Resource transfer examples](../../core/bench/concurrency/mobile-buffer/README.md)

For shared references and slices, `sharedElement` requires every reachable field and element to support shared reads. For transfers, Core checks mobility throughout the representation. Both checks follow fields of records and variants and elements of arrays, cells, buffers and sparse slots. A private type or resource opts into immutable access with `derive share` and transfer with `mobile`. Core still checks its fields. A type parameter with no resident field introduces no requirement. Opaque host storage, custom allocators, untyped owners and anchored positions are ineligible for shared reads.

Two byte windows can address disjoint payloads while using the same descriptor, which carries one auxiliary stack of saved words. Every worker receiving that descriptor and every selected callee must leave its stack untouched, including during save, restore, move and bulk cleanup. A worker may use its own private stack. A generic call can publish a `sharedBank` requirement for each shared argument. Core checks it at instantiation. A separately compiled worker reports which argument positions can have their stacks changed.

#### Restrict worker interactions

A worker must be free of reachable faults. Any reachable foreign provider must permit concurrent calls. For a generic call, the declaration query can publish `workerSafe` with the procedure's type arguments, or an opaque `selectedCall` for a private selection. Core checks the implementation selected by each concrete instance. Unrelated implementations have no bearing on that check.

Use `isolated f(inputs, outputs)?` or `if try isolated f(inputs, outputs)` to require isolation in a logical body. The callee must be worker-safe and free of protocol interactions, choices, external calls, native assembly, ambient operations and opaque host storage, including custom allocators. Core follows selected implementations through recursive calls. An open call can publish an `isolated` requirement on a procedure and its type arguments. The client that supplies the implementation must satisfy that requirement. Packages carry the result for opaque workers. A provider declared thread-safe can still block, so concurrent-call permission alone is insufficient for isolation.

Within an explicit `invoke`, `isolated` or `permit[...]` call, the parenthesized sequence `input, =>, result` supplies one staged actual. For `invoke chroma_edge_flags(mode, =>, edges) ?`, the worker receives a private copy of `mode`. Only success publishes its final value into `edges`. A named grant identifies the corresponding input by `mode`. [Staged results](../../core/spec/SPEC.md#field-snapshots-and-staged-results)

To permit particular interactions, name each effect, its input and optionally a field path. The permission covers that path and its descendants. For example, the key-value server allows the journal operation to write and synchronize `store.file` while the caller holds a guard. [Store guard](../../examples/durable-kv/service/server.vive)

```vive
permit[write@store.file,sync@store.file] log.execute(store,view,req,response,n)
```

Core spells the same bound `call.permit[write@0.file,sync@0.file]` before the callee and its arguments. The checker follows selected methods, callbacks and both exits. It rejects an unknown effect or resource and requires a worker-safe callee. For lock ordering, use the separate [deadlock check](#check-locks-joins-and-channels-for-deadlock).

#### Run jobs with cancellation

`task_pair` consumes two jobs on launch. After the join each job has its own `TaskResult<Value,Error>`, and either payload may own resources. An error requests cooperative cancellation. The sibling may already have completed when the request arrives. If launch is refused, the caller retains both jobs. [Task library and example](../../core/std/sync.md#return-both-typed-results)

`task_group` takes a buffer of mobile jobs implementing `IndependentTask`. Each isolated `run` callback consumes its job and produces a typed value or error. Workers claim jobs from the end of the buffer. Under the queue lock a worker reserves the result slot at the original job index. It then releases the lock, runs the job and fills the slot. An error requests cancellation. Workers stop claiming jobs when they observe the request, so a concurrent claim can still run. All started jobs have joined when the group returns. [Batch example](../../core/std/sync.md#schedule-independent-jobs)

If construction fails, the caller keeps the whole input. After successful construction the caller receives the unstarted prefix in the original buffer and a sparse result for each index in the claimed suffix. A failed thread creation can reduce the number of workers.

A logical procedure can reserve its own result slot in a fixed `destinations<T>` arena. Given `out:ref<destinations<T>>`, `slots.claim(ticket,out,i)?` returns `ticket:destination<T>@out` for one vacant index. Pass that exact view with the ticket. Settle it with `slots.fill(out,ticket,item)` to move in the result, or `slots.cancel(out,ticket)` to return the slot to vacancy. Both consume the ticket. After every loan has ended, the owner uses `slots.finish(results,pool)` to recover readable sparse storage. [Core loan rule](../../core/spec/SPEC.md#vc-005) · [Reserve a result slot](../../core/std/sync.md#reserve-a-result-slot)

<a id="s-task-001"></a>
#### S-TASK-001 - Scoped, copyable results

A value function returning `Result` can use a task scope when its success value is copyable and its launch error has the single value zero. A scope can occur in a block, branch or loop, with further statements after it. Each launch names the enclosing group and binds an observation of the worker's exact nominal result type. Independently, a public function needs [spawn authority](#s-effect-001) whenever it can reach a launch, even if an early return skips it.

The following fragment launches three children in order. The direct call binding `thousands := digit(d)` immediately after the launches selects a foreground worker because it is independent of every `await`. If that binding is absent, the caller has no foreground worker. [Complete module](../tests/concurrency/scopes/source.vive)

```vive
scope digits {
    units := (spawn digits { return digit(a); })?;
    tens := (spawn digits { return optional(b); })?;
    hundreds := (spawn digits { return digit(c); })?;
    thousands := digit(d);
    upper := (await hundreds)*100 + thousands*1000;
    match await tens {
        Ok(n) => { return Ok(upper + n*10 + (await units)); }
        Err(e) => { unused := await units; return Err(e); }
    }
}
```

All started workers join before the parent computes `upper`. Each `await` then consumes an observation and yields its result wherever that type is expected. In the `Err` arm the parent consumes `units` before returning, even though the caller needs only the error. The check applies to every ordinary path.

| Stage | Behavior |
| --- | --- |
| Capture | Before the first launch, the parent takes all snapshots and checked loans. A trapping guard here starts no worker. |
| Launch | Dispatch selects the specialization established for each call. A refusal skips subsequent launches and the foreground worker. The foreground starts only after every launch succeeds. |
| Join | The parent joins all started workers. If any started worker traps, the parent traps after joining, even if a later launch was refused. Otherwise a launch refusal returns error zero with canonical inactive padding, including for a wider parent result. |
| Continue | A worker's own `Result` error is ordinary data, even when its representation equals the launch error. Postfix `?` forwards it only when the error type exactly matches the enclosing error type. A trapping continuation can discard unobserved copyable results because all workers have joined. |

**Observation lifetime.** A scope begins with one or more launch bindings. Its continuation can await children in any order, combine results, branch and edit outer values. Each ordinary path must consume every observation exactly once. Branches that rejoin must agree on which observations remain. An outer observation cannot be consumed in a repeating loop or only on the optional side of a short circuit. Before returning, propagating an error, leaving the scope, opening a new task scope or falling through its closing brace, consume every outstanding observation. Lexical identity determines which binding a shadowed name refers to. Scope-local names expire at the closing brace and a later scope may reuse them. Observations cannot be copied, assigned, captured, passed to helpers or returned. The join barrier gives the continuation all its results at once. This profile has no escaping handle, readiness query or independently resumable continuation.

**Capture rules.** The frontend checks capture names and literals against the selected worker's closed, effect-free body. The same rules apply to the foreground and to all callees. A copyable payload can be a scalar, record or outcome with scalar leaves. Each capture gets an independent snapshot with its active tag and defined padding. A shared view must come from one original read-only `Bytes` or `Words` formal. Workers can reuse an incoming `Bytes` value. Lowering creates a separate checked span for each `Words` reader and checks the selected element's domain on access. The host retains the backing until join. This value-function profile excludes provider calls, arbitrary borrowed roots, owning results and nested launches inside a worker. Use a logical procedure for jobs and results that carry mandatory resources.

<a id="s-task-002"></a>
#### S-TASK-002 - Disjoint mutable byte-window tasks

A mutable scope partitions one incoming `edit Bytes` root into adjacent windows. Each worker has one `edit Bytes` input and may write only through its window. In launch order, followed by the optional foreground, the windows must run in increasing or decreasing address order. The lowest begins at zero, each boundary names the same checked binding on both adjacent windows, and the highest ends at the original extent. Empty windows are allowed.

For example, a three-worker scope can pass `data[0..low]`, `data[low..high]` and `data[high..end]`, where `end := Number(data.len)` or `end:Number := data.len` binds the original extent. Changing or shadowing the extent invalidates the partition. An ordinary edit parameter passed to a read-only formal retains its original sharing restrictions. The checker follows reads and writes through all loaded callees before issuing Core splits. [Mutable window module](../tests/concurrency/scopes/partition.vive)

All window guards run before dispatch. If the third launch fails, the parent joins the first two workers and recovers full access to the buffer, including their writes. The third window retains its incoming contents. [Launch, join and partial-write tests](../tests/component/test_scoped_tasks.py)

#### Evidence for earlier task profiles

The [scalar pair](../tests/concurrency/scalar-pair/README.md), [ordered holdout](../tests/concurrency/scalar-pair/ORDERED.md) and [qualification](../tests/concurrency/scalar-pair/QUALIFIED.json) cover the two-worker profile, including a Linux `EAGAIN` launch refusal. Separate fixtures cover [joined propagation](../tests/concurrency/joined-propagation/QUALIFIED.json), [Result workers](../tests/concurrency/result-workers/QUALIFIED.json), [mixed widths](../tests/concurrency/result-workers/STATUS.md#mixed-width-workers), [two mutable windows](../tests/concurrency/disjoint-byte-workers/QUALIFIED.md) and [imported workers](../tests/concurrency/disjoint-byte-modules/QUALIFIED.md). Each receipt identifies its own inputs and observations. [Original counts and revision history](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/spec/SPEC.md#tasks-observations-and-results)

#### Candidate extension for stored observations

The proposed collection and tuple rules let an observation travel through helpers and ordinary collections while its scope retains responsibility for the job. `spawn group { ... }` would return `Result[Observation[T], SpawnError]`. Success registers the child and transfers its declared captures. Refusal leaves the captures with the caller and registers no child. Capture inference follows known uses and callable contracts. It cannot grant shared mutation or transfer a non-mobile value. The scope owns the job even when a helper creates its observation.

A collection holding an observation must keep the scope live through its dependencies. Dropping the observation leaves the scope responsible for its child. `await observation` observes completion under the result policy. A linear result needs an explicit join or recovery operation, or an admitted terminal action owned by the scope. That duty covers completed but unobserved results on error, early return and cancellation. A discardable result needs an explicit discard contract. Runtime capabilities determine task limits, refusal and scheduling. General spawn cannot silently execute a potentially blocking child inline. Traversal has its own [fallback contract](#vc-014).

The following candidate module illustrates the proposed `std.tasks` capability. The grammar probe checks its syntax. If the second spawn refuses, the scope must join the first child and settle its result before returning `Err`. [Candidate source](examples/tasks.vive)

```vive
module spec.tasks;
import std.tasks;
domain Flag = 0..1;

pub pair() -> Result[(Flag, Flag), tasks.SpawnError] !{spawn, alloc} {
    scope jobs {
        left := (spawn jobs { return 1; })?;
        right := (spawn jobs { return 0; })?;
        return Ok((await left, await right));
    }
}
```

## Cancellation and quiescence

<a id="vc-009"></a>
### VC-009 - Cancellation is a protocol

A cancellation token lets one participant ask another to stop. `cancel_new` creates a mandatory `Cancellation` handle. All its clones see the same request. Once set by `cancel_request`, the request stays set. A worker can use `cancel_check` to take its ordinary refusal path and run cleanup. Release each handle with `cancel_release`. A blocked I/O call may continue until its provider returns. The completed join tells the caller that the worker and its cleanup have finished. [Worker example](../../core/std/tests/sync/stop.vive)

#### Recover a shared value

A `SharedRoot<T>` owns recovery of a mobile value. Locking exchanges a `Shared<T>` handle for the exclusive payload and a mandatory guard that stays on the locking thread. Unlocking consumes the guard, publishes the payload and restores the handle. The unlock synchronizes with the next successful lock on the same cell. Closing a root while any handle or guard is live refuses and leaves the root intact.

Use `shared_with` for an isolated callback. Both ordinary exits preserve edits, release the lock and restore the handle. For a host interaction inside the critical section, use an explicit guard. A [restricted call](#restrict-worker-interactions) can bound the permitted interactions.

`AtomicWord` loads, stores, exchanges, strong compare-and-exchanges and fetch operations are sequentially consistent, as are cancellation requests and checks. Word arithmetic wraps modulo 2⁶⁴. The trusted C11 and pthread provider implements these synchronization operations on native targets. The Reference interpreter cannot execute this provider. [Synchronization API and memory ordering](../../core/std/sync.md)

#### Release storage after an external operation

A driver can distinguish a cancellation request, its acknowledgement, completion of the target operation and quiescence. Backing must remain live while a kernel, device, callback or peer can access it, including after a timeout. Correlation tags remain reserved until the driver can safely retire the event identity.

A cleanup shield, deadline, abort fallback or transfer to a recovery owner requires an admitted policy. Long-lived service owners must declare how shutdown or recovery works. The policy can keep a resource valid throughout a wait without guaranteeing that the wait ends. [Pending-read protocol](../../core/std/resource.md#joining-an-outstanding-read)

![An obligation moves through success, refusal or pending recovery without disappearing](../../assets/spec/obligations.svg)

## Communication and synchronization

<a id="vc-010"></a>
### VC-010 - Protocol safety and progress are distinct

A channel contract specifies the payload type, capacity, custody of its endpoints and permitted operations. A send transfers a non-copyable payload only on the declared outcome. Publication requires stable payload storage and the library's release/acquire ordering. Permission to share a payload follows its type and reachable fields, even when it fits in one word. [Core channel operations](../../core/spec/SPEC.md#vc-010)

When Surface selects a Core network profile, it MUST preserve its admitted endpoint and progress guarantees. The reliable network checker covers finite, straight-line networks of single-producer, single-consumer channels with capacity one. An analysis of actors, recursive networks or distributed peers needs its own assumptions and checking budget. Static concurrency checks concern the program's permitted interactions. Parallel compiler checks and runtime scheduling each need their own evidence.

#### Check locks, joins and channels for deadlock

Declare `fn run [deadlock_free](...)` in a framed procedure or `proc run deadlock_free in ...` in Core to require that the modeled interactions cannot deadlock. Implementations inherit the promise from their method. The checker explores lock, join and channel interactions, including refusal, launch failure and cancellation. It declines unresolved waits, potentially circular lock orders and blocked channel cycles. Schedule exploration is opt-in. The guarantee depends on the provider contracts and model assumptions. Termination, starvation, unchecked peers and arbitrary OS waits lie outside its scope. [Provider contracts and proof assumptions](../../core/std/sync.md#resource-scoped-calls)

The separate Core `JoinPlan` study at `08ad40e` covers heap-only workers and four continuations. Its recombination rule assumes both child exits can be represented in one valid world. Its result is limited to that model and premise. Ordinary Core fork observes the conjunction of its two child results. For the implemented Surface worker calls and their five continuations, see [VC-008](#vc-008). [JoinPlan study](../../core/design/protocol-obligations/fork/README.md)

## Libraries and resource protocols

<a id="vc-011"></a>
### VC-011 - Libraries declare the protocol once

A resource library declares what its handle owns, the states in which each operation is legal and who owns the handle on each outcome. The contract identifies backing storage, access, dependencies, validity, mobility, terminal or recovery actions and host assumptions. A new primitive protocol needs the Core model and the preservation, interference and partition laws required by its admission path. Ordinary libraries reuse those primitives. Applications use functions, records, sums, scopes and containers without restating the protocol graph at each call.

#### Publish or recover an unfinished object

A framed library can keep an unfinished object in a private `resource Draft`. The publisher's signature `take draft:Draft -> result:Handle ! draft` specifies two outcomes. Success transfers the completed handle to the caller. Refusal returns the draft with its partially initialized fields. Call the publisher directly to recover the draft. To discard the draft on refusal, bind the publisher to `publish_pending<Draft,Handle>`, bind a procedure that consumes the draft on either exit to `discard_pending<Draft>`, and call `publish_or_discard`. [Construction guide](../../core/std/resource.md#constructing-an-object-before-publishing-it) · [Core ownership contract](../../core/spec/SPEC.md#vc-011)

#### Preserve phase and instance identity

Two states such as `Pending` and `Ready` can have identical fields and permit different operations. Core's nominal type equality preserves all type arguments, including phantom phase arguments nested in other types. Its pending-read library uses two distinct `ReadJob` phases with the same layout. Type equality and call admission cover those nominal identities. A Surface lowering that needs phase-dependent finalization or instance tracking must use a Core library that checks those obligations, or reject the program. [Pending-read example](../../core/examples/resource/pending-read.vive) · [Core obligation study](../../core/design/protocol-obligations/README.md)

A structural System frame state records which places are occupied. Core rejects duplicate explicitly named layouts within one frame, including field reorderings. One explicit alias for a full or empty layout is legal, as is raw cleanup. A connector that erases the phase into such a layout loses the distinction required by the protocol.

#### Candidate protocol descriptors and file syntax

In the candidate interface, `resource Handle[State];` declares a nominal, opaque, non-copyable family. Only its admitted library may construct, transition or finalize a handle. Client code cannot construct one from scalar bits. The package descriptor must identify the family, states, operations, per-outcome custody, terminal or recovery policy, backing and dependencies, mobility, host assumptions and the selected Core adapter and its laws. An implementation MUST validate the descriptor against the admitted operations and their evidence. S0 specifies the required fields. Serialization in a package manifest remains a proposal.

The following candidate `std.files` example uses `using` to bind each handle under the library's terminal policy. `files.copy` declares which handle it reads and which it edits. `files.FileError` must represent the library's policy for an operation error followed by a cleanup error. The physical file descriptor retains one owner throughout. The grammar probe checks this module's syntax. For runnable file operations, use the [CPU file library](../../core/std/os.md). [Candidate source](examples/files.vive)

```vive
module spec.files;
import std.files;

pub copy_file(view input: files.Path, view output: files.Path)
    -> Result[Unit, files.FileError] !{io, alloc} {
    using source := files.open(input)?;
    using sink := files.create(output)?;
    files.copy(source, sink)?;
    return Ok(());
}
```

The [SSH lifecycle contract](../../docs/vive/07-resources-and-ssh.md#ssh-lifecycle-contract) is a required worked example. Its original notation records the research design.

## Modules, effects and interfaces

<a id="vc-012"></a>
### VC-012 - Public contracts are closed

A caller must be able to check a call using the declaration that the defining module exports. That contract identifies the types, access modes, loan origins, effects and duties on each exit. `pub` exposes the contract to importers. The defining module controls its private declarations and the operations that construct or finalize its resources. [S-MODULE-023](#s-module-023) applies these rules to each selected procedure, including calls across source forms and package implementations.

| What does the caller need to know? | Rule |
| --- | --- |
| Which declaration does this name select? | [Qualified imports and forwarding](#s-module-001) |
| Who holds the backing or owns a returned field? | [Borrowed inputs](#s-module-006) and [owning results](#s-module-012) |
| What may a replacement require or guarantee? | [Package promises](#preserving-a-package-promise) and [spawn authority](#s-effect-001) |
| How is the implementation selected? | [Methods and associated types](#methods-and-associated-types), [dynamic dispatch](#choosing-a-dynamic-implementation) and [lexical captures](#capturing-places-in-a-function) |
| What does a checked edit cover? | [Declaration queries](#inspecting-a-checked-declaration) and [provider-bound edits](#provider-bound-editor) |

#### Resolving an imported name

<a id="s-module-001"></a>
<a id="s-module-002"></a>
<a id="s-module-003"></a>
<a id="s-module-004"></a>
<a id="s-module-005"></a>
**S-MODULE-001 through S-MODULE-005 - Qualified modules and forwarding.** In the standalone value driver, the resolved directory containing the entry file is the project root. An import looks under that root, checks the selected file’s declared module path and binds a qualifier in the importing module. Nested named imports use the same root. The entry filename itself may differ from its module path.

| Declaration | File under the entry directory | Local qualifier |
| --- | --- | --- |
| `import units;` | `units.vive` | `units` |
| `import math.units as u;` | `math/units.vive` | `u` |
| `import std.files;` | `std/files.vive` | `files` |
| `import std.files as f;` | `std/files.vive` | `f` |

If `math.units` imports `math.scales`, the two files are siblings in
`math/`. This also holds when a place procedure imports `math.units`
or the loader stages its files for a build.

If a `std.` import has no project file or editor overlay, the loader searches the installed [value modules](../std/README.md) and then the Core library. A project file with the wrong module name is an error. An indented file import such as `import std/vector.vive` still selects the Core library when the local file is absent.

A bundled value module selects its installed Core provider. The loader checks all selected roots in one import closure. A project copy of a module can declare the same name without selecting that provider. An explicit `--core-library` in a Surface command replaces the whole selection. When the emitted Core file still imports Surface modules, its [`providers` directive](../../core/spec/SPEC.md#importing-files-modules-and-procedures) preserves an explicit selection after relocation. A single export or group that still imports Surface modules retains per-module inference unless the caller selects providers explicitly. Inference requires the original installation. A fully lowered value client imports its selected roots directly. Direct Core admission records the same roots as dependencies for replay. When two import paths reach the same physical value module, their ordered provider selections must agree after resolving paths and removing duplicates.

Imports precede declarations. A qualified name selects a public member of the bound module. Prelude and local names are unqualified. A qualifier named `core` follows ordinary lookup when it names an import. Duplicate qualifiers, duplicate public names within a module and ambiguous names are errors. Native grants belong to the host contract.

A nominal type is identified by its declaring module and member. Through aliases, a diamond of imports or a relocated source tree, every path to that declaration yields the same type. Two domains with equal numeric bounds but different declarations have distinct identities. Header inference expands local and imported aliases using the same substitutions as final type checking. A public alias such as `Index<T>` can name a map of records while preserving the identity and loan origins of its contents. Physical and logical procedures use the same defining identities for local types and explicit specializations.

A value function in a mixed module can import a library that declares only
domains, records or sums. If `modes` declares `pub sum Mode { Idle, Busy }`,
its client can write `import modes as m;` and `start() -> m.Mode => Idle();`.
The compiler checks these declarations with the value functions that
import them. The capture retains their source for replay. An import
chain that supplies a place declaration also keeps its physical file
edges. The compiler checks the types in an intermediate value namespace
even when the client declares only place functions.
[Import selection proof](../../proofs/lean/ViveProofs/Imports/Typed.lean)

The loader reads each canonical file once, checks every incoming module name and retains the authored paths for edit freshness. It distinguishes files currently being loaded from completed imports. A lexical import cycle, conflicting identity, missing file, mismatched module declaration or symlink escape refuses admission. The checker visits every loaded declaration. Calls may be mutually recursive when the signatures close the inference region.

**Forwarding.** With `import math.units as u;`, the declaration `pub limited = u.check(limit:10);` binds the scalar formal `limit` to a typed literal. The new public function inherits the target's remaining inputs, result and effects. A repeated formal, unknown name or out-of-range literal refuses admission. With the first import in a standalone file, expose domains used in public contracts with `pub` and expect module-qualified nominal IDs in API metadata. Import-free files use their original unqualified API names.

**Resource visibility.** `pub resource Name using finish;` exposes the nominal type. Its defining module retains provider mapping and finalizer authority even when another resource has the same physical layout. Each provider binds resources from its own module. A public wrapper can expose a copyable result while keeping its resource private. [Module tests](../tests/component/test_modules.py)

The [initial module corpus](../tests/modules/README.md) records Core, Reference and native observations for the qualified value profile. S-MODULE-002 covered named outcomes, S-MODULE-003 private resources and bodyless bindings to a checked Core provider, and S-MODULE-004 literal forwarding over those public contracts. Read the [original rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-module-001) for that revision's import restrictions. The rules below describe borrowed memory and owning results.

#### Passing borrowed inputs across modules

<a id="s-module-006"></a>
<a id="s-module-007"></a>
<a id="s-module-008"></a>
<a id="s-module-009"></a>
<a id="s-module-010"></a>
<a id="s-module-011"></a>
**S-MODULE-006 through S-MODULE-011 - Imports over borrowed memory.** A module graph can combine readonly `Bytes` and `Words`, editable bytes, scalars, records, resources and checked providers. A helper may forward a whole input or a window under the declared access mode. The window checks its bounds before the call and closes on either return. The caller retains the backing, and earlier writes remain visible on refusal. A returned loan must identify its backing. For example, after a lookup the caller can release a temporary text query if the returned field borrows the collection.

A forwarded name retains its defining type identity, modes and loan origins. Lookup uses the importing module's bindings and the declaring module's visibility. Native authority is specific to the selected provider. Provider-backed byte comparison requires its byte-order provider. [S-LIBRARY-042](#s-library-042) · [Borrowed module checks](../tests/component/test_count_resource_views.py) · [Earlier module rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-module-006)

#### Returning owners across modules

<a id="s-module-012"></a>
<a id="s-module-013"></a>
<a id="s-module-014"></a>
<a id="s-module-015"></a>
<a id="s-module-016"></a>
<a id="s-module-017"></a>
<a id="s-module-018"></a>
<a id="s-module-019"></a>
<a id="s-module-020"></a>
<a id="s-module-021"></a>
<a id="s-module-022"></a>
**S-MODULE-012 through S-MODULE-022 - Owning results across modules.** A function may return an opaque resource with a finalizer, an owning product, a `Result` or a named alternative. The result can come from a matching formal, a constructor, a stored nominal value or another resolved call. An owned argument requires `take`. When a nested call produces an owner, the caller holds that temporary until all arguments finish evaluating. Each temporary is distinct by call site and operand position. Scalar operands are read in source order. A later edit or move preserves the value already read for an earlier argument or store index.

A generated alternative can have zero owners in one case and several in another. Opening a case transfers all active fields. The implementation must register its active owners for cleanup before checking scalar payload domains. Only the declaring module's operations can construct a stored provider variant or operate on an opaque resource. A public signature must name public types. An imported type retains its defining identity.

Source visibility and host export have separate conditions. A public function with an owning frame can be called from another module. To use a word or view ABI, select an entry whose physical contract fits that ABI, such as a public copying wrapper. The composition examples exercise private helpers, returned alternatives, nested arguments and cleanup. [Composition examples](../tests/modules/composition/entry.vive) · [Earlier module rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-module-012)

#### Preserving a package promise

Set `contract = "api.json"` under `[package]` to pin selected public promises. A replacement MUST preserve the declared frame, exact loan origins and exit duties. It may weaken its requirements or strengthen its guarantees. These promises cover generic requirements, permitted effects and provider authority. The editor and compiler enforce the same package contract. In a value-compatible frame with input `x` and fresh word output `y`, the exits `ok(x,y) err(x)` and `ok(=,y) err(=)` both retain `x`. A call can omit its ordinary refusal path only when every possible implementation permits it, including replacements for a default. [Package contracts](../../core/design/packages.md#pin-a-public-promise)

For a self-contained numeric package body, the checker treats each numeric parameter as fixed but abstract at definition and reload. The `numeric` requirement records the signedness, bounds and fixed-width requirements needed for specialization. A replacement may relax them. Each closed instance must satisfy the nominal type, carrier, interval and Core checks. [Numeric domain requirements](../../surface/design/package-numeric-schemes.md)

An optional optimizer summary can say that an index fits a particular view and width on a named exit. A caller can reuse the fact only on that edge while the index and extent remain valid. The optimizer validates each proposed removal against the transformed access. Without a valid proof, the access keeps its ordinary check. Type admission is independent of these summaries. [Bounds checks in the optimizer](../../core/design/loop-optimizer.md#when-a-check-can-disappear)

#### Declaring spawn authority

<a id="s-effect-001"></a>
**S-EFFECT-001 - Explicit bounded spawn authority.** An ordinary Surface value function MAY put `!{spawn}` or `!{}` between its result contract and body. An explicit annotation contributes an `effects` array to the public API and its canonical fingerprint, including an empty array for `!{}`. Omission leaves the field absent. Unknown or duplicate effects, an annotation on a Core binding, or an annotation on an ordinary bodyless function outside a shared package declaration raise `S_EFFECT`. Malformed punctuation is a syntax error.

A shared callable header supplies its advertised grant to a private forwarding implementation. For `leaf = q.id()`, the header must cover the target’s effects, and callers must cover the header’s effects. Further aliases of `leaf` inherit this public bound. A chain of ordinary forwards uses its target’s advertised grant. [Authority through forwarding](../../proofs/lean/ViveProofs/Effects/Forward/Authority.lean)

| Declaration | Spawn requirement |
| --- | --- |
| Public, no annotation or `!{}` | The body and all transitive calls must be free of spawn requirements. |
| Public or private, `!{spawn}` | Callers must account for spawn authority even if the current body launches no child. |
| Private, no annotation | Infer the requirement from the checked call graph. An explicit private annotation sets an upper bound. |

A public function MUST declare any spawn authority required transitively. Every originally public declaration MUST retain its explicit or omitted bound across imports and forwarding, including when linking makes its native representation private. Only genuinely private unannotated helpers use private inference. Changing an unrelated private body preserves the selected public API. A body edit uses the parsed body span after the effect annotation.

A shared package declaration supplies the callable effect bound, including when the separate implementation is an ordinary function of the same name. For `pub leaf(x:N)->N !{spawn};`, both `implements leaf(x) { return x; }` and `leaf(x:N)->N { return x; }` give callers the declared `!{spawn}` requirement. The ordinary implementation can additionally promise `!{}` for its own body. The checker then rules out task scopes and calls requiring spawn within that body. An implementation that declares `!{spawn}` needs a shared signature that permits it. [Checked implementations](../../proofs/lean/ViveProofs/Effects/Package/Implementation.lean)

The annotation authorizes the source-level interaction. [S-TASK-001](#s-task-001) defines which child executions the value connector admits. Host operations require their own Core grants. The **candidate** general effect system also names finite capabilities such as `alloc`, `io`, `net`, `clock`, `random` and `unsafe`. Its public signatures would declare the full bound, with omission denoting purity. Private effects could be inferred within the bound. Implementations must satisfy the published bound. Progress and external responses require separate guarantees. The proposal leaves dynamic dispatch optional.

#### Methods and associated types

An interface declares methods and associated types. The first input is `Self` or `ref<Self>`. The receiver's module owns the implementation, or the interface's module does for a primitive receiver. Each implementation supplies every member exactly once. The receiver fixes the associated types in declaration order, including output types absent from the inputs. After substitution, target and method must agree on types, by-value copying, both exit masks and loan origins. A method promising read access cannot select a target that needs edit access. Specialization checks the selected static requirements.

An indented or braced logical interface can place a shared input group after
its name, as in `interface Reader self:&Self` or `dynamic Sink(..Context)`.
Each method starts with those inputs in the declared order and modes, followed
by its own inputs. The shared group uses the same syntax as the inputs of a
named signature. Its names are in scope for result annotations, including
loans such as `@self`. The complete method must have distinct input names.
An implementation receives the complete input list. A method can default a
trailing input with or without parentheses. For example, given
`interface Reader { read self:&Self step:word=5 -> word; }`,
`reader.read()?` supplies 5 and `reader.read(3)?` supplies 3.

For example, `pub interface Accumulate { type Item; fn push(edit self:Self, item:Item); }` declares a method. `impl Accumulate for Total { type Item = word; push = add; }` binds its target. The caller writes `Accumulate.push(edit total,n)?;`. In an indented module, indent the members under their declaration. [Interface and dispatch examples](../../core/std/accumulate.md)

With `import accumulate as lib`, write `impl lib.Accumulate for Total`. Receiver calls and associated types refer to the interface exported by `accumulate` under any visible alias, in both standalone files and packages. An implementation of a private interface stays in its declaring file, even if another file exports an interface with the same name.

A generic implementation such as `impl<T> Read for Cell<T>` applies the receiver constructor to all implementation parameters in order. Associated types can depend on those parameters. Targets correspond by parameter position. Generic and concrete implementations must be disjoint. After alias resolution, sibling methods must agree on the receiver and associated-type domain. The interface query reports the ordered members and method families.

Write `reader.weight(input)?` to pass the place `reader` as the first argument. An explicitly qualified procedure or interface member takes priority. Otherwise Vive tries the written receiver type's procedures, then those of the pointee for a shared reference, then a visible interface bound to the receiver. If these lookups miss, a transparent type alias also admits the ordinary procedures of its fully expanded type. For example, with `type Source = &Decoder`, a `reader:Source` can call `Decoder_weight` through `reader.weight(input)?`. A `Source_weight` procedure or a bound `weight` method still takes precedence. If all type-specific lookups miss, Vive looks for `weight` in the caller's scope. If this lookup also misses, Vive checks the bound namespaces offering `weight`. The declared input must match the receiver after resolving aliases and type arguments. Aliases of the same visible declaration count once, including through packed dependencies. If two distinct procedures match, name the full procedure. Vive selects the method before applying explicit type arguments. For the `Accumulate` implementation above, `total.push<Total,word>(n)?` specifies `Self` and `Item`. With `total.push(n)?`, Vive infers both from the receiver and the other arguments.

A package qualifier or a reserved protocol or control namespace cannot
fall back to a free procedure. For a storage name such as `buffer` or
`owner`, only an exact [instruction spelling](../../core/Vive/Source/StorageOps.lean)
prevents that fallback. For example, `owner.advance(n)?` can call a free
`advance`. The instruction `owner.grow(dst, n)?` keeps both operands.

The receiver can be a named place or a path through record fields and indexed elements. In `rows[next()?].advance(n)?`, the caller evaluates `next()?` once before `n`, just as in `advance(edit rows[next()?], n)?` when the first input is an edit. Parentheses select a method when a field has the same name. Use parentheses for a receiver call in statement position. If two interfaces match, name the interface. An unconstrained type parameter does not select an implementation. In a generic helper, write `Accumulate.push(edit state,n)?` or add `calls Accumulate: push` to an indented file and write `state.push(n)?`. If the selected procedure declares its first live input as `edit`, a receiver call supplies that edit. For example, `pair.advance(n)?` calls `Pair_advance(edit pair, n)?` when `Pair_advance` declares `edit pair:Pair`. The usual checks for writable storage and conflicting loans still apply. Use `pair:&Pair` to give a procedure read-only access to the record. For this input, `row.pair.read(n)?` borrows `&row.pair` before evaluating `n`. A receiver that is already a shared reference passes through unchanged. Other arguments follow the ordinary call rules. To transfer the receiver, name the procedure and pass `move pair` explicitly. [Imported methods and returned loans](../../core/tests/integration/callable/client.vive)

#### Choosing a dynamic implementation

**Closed alternatives.** `dynamic Op = Accumulate<word> { Sum:Total, Max:Largest }` declares a nominal variant. Each alternative satisfies the same associated-type tuple. Dispatch uses an exhaustive checked match. A shared receiver lends the selected payload. A consuming receiver restores its case on exits that retain it. Aliases and compiled packages preserve the defining identities, static bindings and required generic bodies.

**Inline receiver contract.** An open receiver can declare a method
list under `dynamic Reader` or inside `dynamic Reader { … }`.
This declares `interface Reader` and binds `dynamic Reader = Reader`.
The same visibility applies to both declarations. In an inline open
contract the first input defaults to `&Self` by position. An explicit
type or a named place type takes precedence. A vacant `ref<T>` or
`slice<T>` with an omitted origin borrows from that first input,
including when an alias supplies the result type or another input
is borrowed. The frontend resolves the type before applying this rule.
It checks explicit origins and slot modes as declared. In an
interface or inline dynamic receiver, `fn` is optional before
a method name other than `type` or `fn`. Use a separate named
contract to bind associated types or enumerate alternatives.

**Open host table.** `pub dynamic Decoder = Decode<word>;` fixes the associated types and leaves the implementation to the host. Each method takes `ref<Self>`. A `ref<Decoder>` borrows a host-created descriptor containing an opaque state pointer and a pointer to a table of typed function pointers. The host owns the descriptor. The declaration query lists its table slots in declaration order under `openMethods`. Borrowed inputs follow the scoped C ABI. Besides `edit b:mutbytes`, a method may
declare `edit value:T` for a `repr C` product or `edit rows:mutview<T>`
for a contiguous range. Every scalar leaf of an editable object
must admit all bit patterns. A record is passed by mutable pointer.
A range passes a mutable element pointer and count, with a null pointer
for an empty range. Writes completed before refusal persist.
Direct typed access by a host requires a live object of the declared
type at each address. These promises also apply to calls through
a table from an inline export.

An open method can return a shared reference or slice on success.
The exact lender must be the receiver, for example
`fn samples(self:ref<Self>) -> data:slice<u32>@self`.
For a public C object, the host writes a pointer through `const T **`
and, for a slice, an element count through `size_t *`. It must supply
valid storage and keep the data immutable for the full borrow, including during other
calls through the table. An ordinary C object must admit all bit
patterns. A `slice<bytes>` can lend a table of `vv_bytes` descriptors.
The same lifetime applies to the bytes each one names.
A reference to a private mobile owner uses the
[read-only descriptor](#native-wrapper-and-target-admission) for that type.

A shared `ref<I>` or `slice<I>` can borrow open interface descriptors,
including the receiver type itself. This applies to host inputs,
scoped foreign calls and open method results. The callee can invoke
a method through `&items[i]` without copying the descriptor. The host
keeps the descriptor, its table and its context valid through the last
derived loan. A captured address cannot bypass a live Vive loan.
Pass any edits to such places explicitly. See the [callable list
example](../../core/tests/integration/open_interface/README.md#call-a-list-of-workers).

A `ref<slots<T>>` or `ref<buffer<T>>` result uses a pointer to the
original read-only host handle. Its residents must be disposable.
Refusal must leave all outputs vacant. A null, faulted or differently
bound handle refuses before any result is published. Only a host
table can return a handle. See the [provider obligations](../../core/tests/integration/open_interface/README.md#borrow-from-the-receiver).

The generated C header defines `VV_METHODS_<descriptor>(visitor, context)`
for each open table. Use the descriptor's C type name in the macro name.
It expands to comma-separated calls of `visitor(context, method)` in
table order. The [binding example](../../core/tests/integration/open_interface/README.md#bind-methods-by-name)
uses the list to select the host methods. The host still supplies
their implementations and the state pointer.

With `VIVE_CPP_SPANS` in C++20, `vive::returns<Descriptor>::call_name`
names the success payload of method `name`. It is `void` for no
outputs, the output type for one, a pair for two and a tuple for more,
in declaration order. These [C++ aliases](../../core/tests/integration/open_interface/README.md#name-the-result-of-a-host-method)
preserve the existing status, borrowing and transfer rules.

For a typed host, `vive::borrowed::callback<Descriptor>(host)` can
select methods by name. A host can grant `vive::methods<Descriptor>`
access to private members. Explicit member pointers take precedence.
For a single method, an unambiguous `operator()` takes precedence over
lookup by name. This adapter requires a non-throwing receiver.

A method with no fresh results can bind a `vive::bound_call` field of
the host. The generated C++ interface checks each method's logical
inputs before splitting ranges into pointers and counts. A singleton
window can supply one object of the same type and mutability.
[Mixed receiver example](../../core/tests/integration/open_interface/README.md#borrow-several-workers-through-one-receiver)

With C++ exceptions enabled, [`vive::borrowed::invoke<Request>`](../../core/tests/integration/open_interface/README.md#preserve-host-exceptions)
borrows the host for one synchronous call. The entry's first input
selects the interface. A host exception returns a refusal to Vive.
Only after the entry returns false does the adapter rethrow the first
exception from that invocation. A successful recovery returns true.
An explicit `host_calls` scope can bind several interfaces and preserve
the first exception until `rethrow()` consumes it. The scope and host
must outlive all calls through those bindings.

An interface binding can use [`vive::borrowed::on_loan`](../../core/design/packages.md#reenter-a-store-from-a-host-method)
to select a stationary slot or buffer store from the receiver. The
adapter binds one leading edit loan, optionally preceded by the exact
context types the host elects to omit. A store mismatch refuses before
dispatch. Later operands keep their order and any other loans remain
explicit. Leaving the callback restores the previous loan.

A host method may edit existing storage with disposable elements.

| Parameter | Callback argument | Bind to the original owner |
| --- | --- | --- |
| `edit state:slots<T>` | `vv_slot_loan *` | `vv_slot_loan_bind(loan, owner)` |
| `edit data:buffer<T>` | `vv_buffer_loan *` | `vv_buffer_loan_bind(loan, owner)` |

Binding returns a handle only for the exact store lent by the caller. A local
store has no matching host handle. Use the returned handle for nested
calls. The host must keep it in place, avoid other aliases and stop
using the loan on return. It cannot reset or transfer the owner.
Edits survive either ordinary exit. If a nested call faults and disables
a bound handle, the fault propagates before the callback can publish
results, even if it returns true. The caller
settles its remaining editable stores. A host must supply this method
itself because `export-vtable` cannot name the original handle.
[Store and host example](../../core/tests/integration/open_interface/README.md#reenter-a-package-with-a-store)

An open method can read a mobile record through a parameter such
as `job:&Print`. The host receives the address and disposer domain
of the borrowed value. It may pass that reader to a nested call
in the same package and must release all such borrows before
the callback returns. The lender keeps the value on both exits.
[Shared reader example](../../core/design/packages.md#borrow-a-mobile-record-from-a-host-method)

An open method can also edit a mobile record held by a move-only host
owner. Its fields must admit inline storage and disposal. Each edited record
has its own typed loan. A host may bind the exact live carrier or open a
scoped temporary for a projected field. End dependent borrows before the
visit ends. Closing the temporary restores the edited record even on
ordinary refusal. A nested fault retires the edited owners, prevents further
use of the failed loan and propagates before any output is published.
The method cannot enter a context that excludes such faults. See the
[C and C++ borrowing example](../../core/design/packages.md#edit-a-mobile-record-from-a-host-method).

A host method can take a disposable buffer, slot store or mobile owner.
Write `take data:buffer<T>`, `take items:slots<T>` or `take job:Print`.
A mobile owner can hold a private record, variant or fixed array.
Pass a named owner with `move`, or supply a fresh result.

Until the method starts, the caller owns the value. Delivery transfers
ownership on **both** success and refusal. A nested fault retires any
edited owners under the loan rule above. The host keeps custody of
the transferred value. Only a host-supplied table can take an owner.
A scalar or other ordinary C value retains its by-value ABI when taken.
A borrowed view must remain live on both exits.

The C++ adapter passes a move-only owner by value. In C, move the value
and its disposer out of the transfer or dispose of it before returning.
Keep the library loaded until the last owner is disposed.

A host method can also return an owner of any of these types. Use the
type itself as a success-only result. A returned `ref<T>@self` still
borrows from the receiver. An owner result has no lender.

A method returning an owner can refuse only with all its outputs vacant.
It receives vacant staging slots in C. On either return the host hands
over every initialized carrier. Before publishing any result, the
caller checks that each owner is live, has the package disposer and
that every handle loan is valid. An invalid result causes refusal.
A nested fault takes precedence. Refusal and fault release staged
owners in reverse order using their own disposers. A host must provide
a valid value and matching disposer for every initialized carrier.
An ordinary refusal keeps edits to existing inputs.

[Store example](../../core/design/packages.md#transfer-a-store-to-a-host-method)
· [Mobile owner example](../../core/design/packages.md#transfer-a-mobile-value-to-a-host-method)
· [Return an owner](../../core/design/packages.md#return-an-owner-from-a-host-method)
· [Checked custody](../../proofs/lean/ViveProofs/Cost/NativeLayout/Slots.lean)

An indented declaration can start with `dynamic Name = Interface<Type>` and optionally `private` before `dynamic`. The header alone declares an open host table. Indented rows of `Tag:Type` alternatives describe a closed variant. A comma or semicolon separates alternatives on one row, and a physical row boundary separates consecutive rows. Only the final row permits a trailing delimiter. An empty braced list also declares an open table. [Indented interface grammar](../../proofs/lean/ViveProofs/Parser/Frames/Indented.lean)

`nativeC export-vtable FILE VIEW RECEIVER SYMBOL OUT_DIR` specializes an implementation and emits a C header and constant table. It requires C-representable state and fresh results published only on success. Refusal or fault returns false without publishing results. Reachable indirect dispatch requires the declaring module's foreign grant. The host supplies matching state and table, keeps the library and memory live, and honors the synchronous, non-escaping, non-unwinding contract. A host table requires native execution. [Plugin and host](../../core/tests/integration/open_interface/README.md)

#### Capturing places in a function

A local `f := fn(x:word) -> result:word { return x +% count; };` captures `count` at the function's declaration. `let f = fn ...` gives the same binding. An indented body or an expression body such as `f := fn => count` works too. Without a body, `x := fn`, `x:word := fn` and `let x = fn(arg)?` read a place or call a procedure named `fn`. Read and edit captures refer to their original places even under shadowing. A consuming use transfers the capture at declaration and consumes it on invocation. `move fn` transfers every capture at declaration. The compiler lifts the body to a private worker with ordinary call and loan checks.

A stored `f:Transform<word> := fn { ... };` or `let f:Transform<word> = fn { ... };` constructs a private nominal environment implementing a single-method interface. An indented procedure puts the body beneath the binding. The closure inherits the method signature without its receiver, or can declare an explicit procedure signature. Associated types and captured fields can use enclosing type parameters that specialization later resolves. A read capture duplicates its value. Edit and take captures move into the environment. A moving closure also transfers read captures. Editing a capture requires a writable receiver, and consuming one requires a taking receiver. The environment and its uses must satisfy ownership and mobility checks. A capture of a fragment's private local keeps its lexical identity and has a distinct environment field. [Private captures](../../core/tests/integration/callable/private.vive) · [Lexical and stored closures](../../core/tests/integration/callable/closure.vive)

In a logical procedure, `using task:Read := fn { … };` declares a stored
function and registers `using task` after construction. The variant
`using on fail task:Read := fn { … };` registers cleanup only on refusal.
The callable and its captures must permit disposal and remain live
on every exit that runs the cleanup.
Both forms allow `=` in place of `:=`. An indented function body belongs
to the stored callable. Subsequent statements in the enclosing block
can use the callable until its scope ends.
If an expression on the declaration line supplies the complete
function body, indent the caller's statements to limit the cleanup
scope to those statements.

With no explicit parameter list, `fn =>` inherits the stored callable's
method inputs and exits. For example, `using read:Sample := fn => input`
can implement `fn get(self:ref<Self>, input:u8) -> value:u8` without a
`places:` default. A single fresh result is anonymous, so the method's
result name does not hide a captured place. A returned input keeps its
name. Supply multiple results in method order, as in
`fn => input, input +% 1`.
[Capturing an outer name](../../core/tests/integration/callable/implement.vive)
· [Returning a generic owner](../../core/tests/integration/callable/generic.vive)

For a method with one fresh result, an explicit input list such as
`fn(x, y) => &x` can rename the parameters. Their method types apply
in declaration order. Written annotations and named place types take
precedence. Write the input modes in the list. The result takes its
type from the method, including the loan source under its local name.
For a method returning `ref<word>@first`, the example borrows the first
input `x`. Borrowing `y` fails the origin check.
The input list expands named signatures before binding the result's
lenders. Given `signature Loan data:ref<word>` and
`signature Pair ..left:Loan ..right:Loan`, write
`fn(..Pair) => &left.data` or put `return &left.data` in a block
after `fn(..Pair) =>`. If the method takes `..Pair`, its inherited
input names include the same qualified paths in both body forms.
An input group of the method shadows the enclosing group of the same name.
For example, the method can borrow `left.box.data` while its caller uses
`left.box` as a word.
[Renamed inputs and result loan](../../core/tests/integration/source_forms/logical_calls/declarations.py)

#### Inspecting a checked declaration

`./surface/vive core-api FILE` uses the running Surface compiler to obtain Core’s public [checked declaration query](../../core/spec/SPEC.md#declaration-queries). Standard names and paths follow the same project and bundled library lookup as `signature`. Use `./std/` to require a local file. Add `--within` for the entry file’s lexical view. Repeat `--select NAME` to return only the named procedures and the types they depend on. Selection preserves declaration order and happens after Core checks the entire graph. [Query examples and toolchain options](../tests/interfaces/README.md#query-adapter)

Use `./dev coverage FILE PROCEDURE` or `./dev coverage PROJECT MODULE.MEMBER` to inspect proofs and assumptions for one entry. For a resolved graph and selected input-preservation plan, Core's typing decision succeeds exactly when its rules admit a derivation. The Surface decision covers resolved value annotations. Separate certificates relate expanded source, selected bodies and Reference execution. Lexical expansion, external replies and native rendering have separate trust boundaries. For an unfinished expression, the editor can report its type and exit duties using a typed hole. Executable builds require the completed body. [Proof coverage](../../core/design/checked-declarations.md#check-proof-coverage) · [Core typing decision](../../core/design/explicit-typing.md) · [Surface decision](../../surface/design/inference-proof.md) · [Typed holes](../../editors/vive/README.md#typed-holes)

Core identifies a borrowed host declaration in checked nominal metadata with `hostView: true`. Surface query and selection tools MUST preserve the marker and the complete reachable schema. Host admission requires explicit metadata, including when reading output from an older tool. Record shape, packing visibility and use sites are insufficient evidence. A host connector needs its own checked ownership contract and ABI qualification. [Core classification rule](../../core/spec/SPEC.md#vc-012)

<a id="provider-bound-editor"></a>
#### Editing a body against a provider

The experimental `./surface/vive edit` command replaces one value function body in the entry file, including its braces or the opening `=>` and final `;`. Select the provider explicitly with `--core-library FILE`. Its revision covers the complete Surface source graph and the ordered canonical paths and exact texts loaded by Core, including private bodies and unused imports. Without a provider the revision covers the Surface sources alone. Compiler identity, foreign implementations, tests and intent are outside either revision. The Surface frontend reads the provider by default. Setting `--lake PATH` or `LAKE` selects a separate interpreted reader. An explicit `--core-query interpreted` or `--core-query compiled` selects the corresponding Lake reader. All readers reload the provider for the final check. [Checked body edits](../EDITING.md)

1. Run `inspect` with the source, `--entry NAME` and provider options. Keep the returned revision. With `--context`, inspection uses the same checked model and final source/provider checks to return required nominal types, direct callee contracts and caller names. The context covers signatures. Flow-sensitive custody, effect summaries and `custody_basis` are outside its scope. On semantic failure, inspection returns the diagnostic and `context_status: unavailable-surface-check-failed` without context. Only `inspect --core-library` accepts `--context`. Other routes reject it with `E_ARGUMENT` before querying or writing.
2. Run `apply` with the same selection, `--expect REVISION` and `--body-file FILE`. The writer checks the complete proposed Surface graph and rechecks source and provider freshness before replacing the root file. Its cooperative lock and `fsync` cover one file. An external writer can race the final checks. The result reports `core_admission: not-run`. Provider execution, native execution and foreign grants require separate commands.
3. Inspect again after an import changes target. The provider revision includes redirected imports even when both targets are already in the loaded files. Source and edit refusals exit 2. Refresh, I/O and malformed-envelope failures exit 3 without using stale results. If writing the response fails after replacement, inspect the current source to determine whether the edit took effect.

## Host data and foreign calls

<a id="vc-013"></a>
### VC-013 - The selected host path must admit the values

A Surface declaration describes the values and places a call requires. Core checks how the caller supplies those inputs and what becomes live on each exit. A native export also needs a representation for every value crossing the boundary. The caller supplies storage with the declared layout, lifetime and separation. A foreign operation requires a grant for its declaring module, including when it is reached through another procedure. [Core host admission](../../core/spec/SPEC.md#vc-013) · [CPU target matrix](../../docs/spec/CPU.md)

| What crosses the boundary | Where to start |
| --- | --- |
| A Surface call to a public Core procedure | [Binding a Core provider](#binding-a-core-provider) for input names, result slots and explicit instances |
| Bytes or words in caller-owned memory | [Borrowed bytes and word spans](#borrowed-bytes-and-word-spans) for access modes, windows, indexed operations and search |
| A collection used through a checked provider | [Word vectors](#word-vectors), [word deques](#word-deques), [word hash maps](#word-hash-maps) and [binding collections to Core](#binding-collections-to-core) |
| A record owned by the application | [Borrowing host records](#borrowing-host-records) for value functions or [framed procedures](#borrowing-application-records-in-framed-procedures) for a typed place |
| A call out to C, possibly with a call back into Vive | [C providers and synchronous callbacks](#c-providers-and-synchronous-callbacks) |
| A public entry called from Core, C or Rust | [Exporting callable entries](#exporting-callable-entries), [native target admission](#native-wrapper-and-target-admission) and [Rust bindings](#rust-bindings-and-owned-values) |

For commands that build a program or a host library, follow the [build guide](../BUILDING.md). Each rule below describes the named interface. Apply [S-MODULE-023](#s-module-023) when composing procedures across a module graph. Fixture reports describe the revisions they exercised. The [archived chapter](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/spec/SPEC.md#host-data-and-foreign-calls) retains the sequence of earlier qualifications.

### Binding a Core provider

<a id="s-library-001"></a>
**S-LIBRARY-001 - Explicit checked Core word bindings.** Supply `--core-library FILE` to bind a private, bodyless Surface prototype to a public procedure in a checked Core file. By default, the names match. For the word interface, every prototype MUST declare its scalar input domains and its outcome, even if the module never calls it. Use `Result[A,E]` with scalar payloads or a named sum with exactly the alternatives `Ok` and `Err`. Its fields are numeric or `Bool`. The target name `surface_export` is reserved. For a named or generic target, see [S-LIBRARY-002](#s-library-002).

```vive
module word_client;
pub domain N = 0..9;
pub sum Answer { Err(N), Ok(N,N) }
deliver(n:N) -> Answer;
pub run(n:N) -> Answer { return deliver(n); }
```

In this module `deliver` must take a live Core word named `n`. Success must supply two words for `Ok`, and refusal one word for `Err`. The declaration places `Err` first, so success selects the second alternative. Each active payload must fit `0..9`.

**Mapping arguments.** The compiler queries the provider's public interface. After any explicit instantiation, the word binding requires plain words without loans. Surface parameter names MUST match the live Core inputs exactly. Evaluate arguments once, from left to right in Surface order. Repeated uses of a binding get distinct copies. Place those copies in the Core frame by name. The callee may retain, edit or consume each copy on either exit. An input that survives the call is still an input. The selected payload comes from places that were vacant on entry.

**Mapping results.** Read the selected exit's newly live words in Core declaration order. Names such as `value` and `error` have no special meaning. The exits may share a vacant formal. Every vacant formal must be accounted for.

| Declared outcome | Required payload on the selected exit |
| --- | --- |
| Scalar `Result[A,E]` | One fresh word. If the declared domain contains exactly one value, the word may be absent and the caller reconstructs that value, including a nonzero singleton. A present word always requires a domain check. `Bool` has two values. |
| Named `Ok` or `Err` alternative | One fresh word per field, including singleton fields. An empty alternative requires zero words. Success constructs `Ok` and refusal constructs `Err`. Alternative order determines the tag. The carrier reserves space for the widest alternative and fills inactive words with zero. |

Copy all active payloads before restoring or dropping call-local storage. Each field MUST satisfy its own domain, including `0` or `1` for `Bool`. A call with zero arguments or an ignored result still executes and checks the payload. Invalid Surface inputs or payloads trap. A Core fault unwinds the program. An ordinary refusal constructs the declared outcome. At the native scalar boundary, a false call status leaves caller outputs untouched and carries no Reference diagnostic. [Word admission qualification](../tests/libraries/multi-output/admission/CANDIDATE.md) · [Scalar bridge](../tests/libraries/README.md) · [Singleton cases](../tests/libraries/singletons/README.md) · [Consumed input copies](../tests/libraries/consumed-words/README.md)

**Selecting an entry.** With `--core-library FILE`, a scalar entry can use the provider inside its body. `emit-core`, `run` and `build` bind the arguments from `--inputs` in a generated `main` with the provider import. In the [two-map example](../RESOURCES.md#follow-two-owners-through-a-lookup), `get` returns a word, so it can run this way. To expose the structured `Result[Found,Code]` returned by the same module’s `run` procedure, select it with `emit-core-export --entry run` and supply arguments at call time. The linked program requires Core admission. Native foreign calls also require a grant for the module declaring each leaf. Selecting a Core provider supplies its definitions without granting foreign authority.

**Resolving the provider.** Surface resolves a relative provider path from the working directory when loading the program. Core resolves the generated `.vive` import from the emitted file’s directory. For `emit-core` on standard output, Surface uses the working directory as the import base. For `emit-core-export` with a provider, supply `--output FILE` to set the base. The import path must fit one Core token. Moving the generated file MUST preserve the requested provider identity and lexical symlink spelling.

The checker, API query, context inspector and provider-bound editor use the same provider contract. An inspection can return a diagnostic for repairable source in a successful tool response. An API fingerprint describes the public Surface contract. An edit revision covers the full loaded Surface and Core files, including private and unused declarations, and their canonical targets. After a dependency changes, regenerate and recheck the linked program. [Provider selection](../../core/Vive/Surface/Provider.lean) · [Binding preparation](../../core/Vive/Surface/Provider/Prepare.lean)

<a id="s-library-002"></a>
**S-LIBRARY-002 - Explicit private Core instances.** Add `= procedure[word]` to a typed prototype to select a particular public Core procedure. Supply one explicit `word` per type parameter. Omit brackets for a nongeneric target. The provider checker substitutes the actual type into each formal and checks its requirements. A `word` can satisfy a key requirement. Order and floating constraints require a separate binding. Empty brackets, a missing or extra argument, an inaccessible procedure and the reserved target `surface_export` reject. In this excerpt the finalizer fixes the representation of `Numbers`. The [complete client](https://github.com/vive-code-lang/vive/blob/50d3a459cd11cf65a49d6e76bdda22db9c6a9303/surface/tests/collections/direct/candidate.surface.vive) includes the numeric domains.

```vive
resource Numbers using release;
acquire(cap:Count) -> Result[Numbers,Refused] = vector_init[word];
push(edit numbers:Numbers, item:Item) -> Result[Done,Refused] = vector_push[word];
pop(edit numbers:Numbers) -> Result[Item,Empty] = vector_pop[word];
release(take numbers:Numbers) -> Result[Done,Done] = vector_drop[word];
```

For this explicit owner binding, the finalizer MUST take one live owner and consume it on both ordinary exits. Its type uniquely determines either `buffer<word>` or a closed, opaque Core nominal with word arguments. Exposed, borrowed, anchored, paired, slice-attached and host-owned representations fall outside this binding. Every operation on the resource MUST name an explicit target with that same carrier and the declared acquisition, edit or take behavior. Resolve the finalizer independently of declaration order. Two Surface resources that use the same carrier still have distinct identities and defining-module finalizers.

Apply the [ownership rules](#vc-004) at joins, loop edges, helper calls, ordinary cleanup and modeled traps. [S-MODULE-005](#s-module-005) describes public resource operations in the defining module. The public word ABI transports scalar values and outcomes. Explicit instance calls use the argument copies and result mapping of [S-LIBRARY-001](#s-library-001), restoring vacant temporaries before payload checks. Implicit owner and transition profiles have their own input-retention requirements. [Collection qualification](../tests/collections/direct/README.md#surface-qualification)

**Earlier byte-window adapter.** The internal read-only byte experiment passed a whole descriptor to a private Core adapter and transported either provider outcome through its success slots. A window check that failed before provider entry took the caller's trap edge. The [window-outcome regression](../tests/libraries/borrowed-bytes/window-outcomes/README.md) exercises both exits and ignored invalid payloads. The [private byte candidate](../tests/libraries/borrowed-bytes/admission/CANDIDATE.md) resolved declared types named `Bytes` before the builtin. The public interface is described under [borrowed bytes and word spans](#borrowed-bytes-and-word-spans).

### Borrowed bytes and word spans

A value function can borrow a caller's storage for a synchronous call. Choose
the parameter type by the unit of indexing and the mode by the access the
function needs.

| Parameter | Core input | Index and length unit | Access |
| --- | --- | --- | --- |
| `view input:Bytes` | `bytes` | Byte | Shared read |
| `edit input:Bytes` | `mutbytes` | Byte | Exclusive read and write |
| `view input:Words` | `span` | Unsigned 64-bit word | Shared read |

<a id="s-library-003"></a>
<a id="s-library-004"></a>
**S-LIBRARY-003 and S-LIBRARY-004 - Read-only inputs.** The caller owns
the backing storage. Its descriptor must be live on entry and retained on
both ordinary exits. A helper, including an imported public helper, may
forward the descriptor or a window for the duration of a call. It cannot
rebind, store, consume or return the descriptor as an owner. These rules
apply to the built-in types. A nominal declaration named `Bytes` or `Words`
keeps its declared identity.

For an explicit binding, match each argument to the checked Core formal by
name. Evaluate arguments once in source order and obtain each output from
the position declared for the active outcome. A provider can return an
ordinary error, including `Err(0)`. A failed domain or range check traps.
At a host boundary, the caller supplies initialized storage throughout the
call. Before entry the wrapper checks that the extent is representable and
that regions requiring separate backing are disjoint.
[Borrowed-input tests](../tests/component/test_count_resource_views.py) ·
[Earlier input rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-library-003)

#### Passing a window to a helper

<a id="s-library-012"></a>
**S-LIBRARY-012 - Editable bytes.** Pass `edit input:Bytes` when the
callee needs exclusive access to the caller's bytes. Only an editable
input can satisfy an edit parameter.

<a id="s-library-013"></a>
**S-LIBRARY-013 - Editable byte windows.** In a braced scalar procedure, the argument
`input[first..last]` gives a helper or provider the bytes from `first`
up to, but excluding, `last`. Evaluate `first` once, then `last` once,
and save both values. Check `first <= last <= input.len` before evaluating
the next argument or entering the callee. An empty window at the end is
valid, including `[0..0]` on empty storage.

The callee indexes from zero within its window. A nested window uses its
immediate parent's extent. Either ordinary exit closes the window and
restores the caller's original extent. A write through the window changes
the backing storage as it happens, so a later refusal or trap preserves
completed writes.

<a id="s-library-014"></a>
**S-LIBRARY-014 - Passing editable bytes for reading.** A helper or
provider with a `view` parameter can receive an editable input or a window
of it. The call uses a checked read-only Core frame. The caller regains
edit access on return.

<a id="s-library-015"></a>
<a id="s-library-016"></a>
<a id="s-library-017"></a>
**S-LIBRARY-015 through S-LIBRARY-017 - Read-only word windows.** Word
windows use the same endpoint evaluation order, bounds and lifetime as
byte windows, with indices measured in elements. A window may supply a
provider's retained Core span (S-LIBRARY-015), a Surface helper's
`view input:Words` parameter (S-LIBRARY-016), or an imported library
function with that contract (S-LIBRARY-017). Forwarding preserves the
selected function's access mode.
[Import rules](#s-module-011) · [Core byte windows](../../core/spec/SPEC.md#vc-005) ·
[Earlier window rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-library-012)

#### Reading and writing an element

<a id="s-library-018"></a>
<a id="s-library-019"></a>
**S-LIBRARY-018 and S-LIBRARY-019 - Checked reads.** For a word span
(S-LIBRARY-018) or byte input (S-LIBRARY-019), write
`Value(input[index])` to load one element into the declared numeric domain
`Value`. The index must be a literal that fits an unsigned word or an
expression with its own numeric domain. Evaluate the index once, check the
bounds, load the element and check that it fits `Value`. This establishes
a domain guarantee for the selected element only. Use `Count(input.len)`
to check that the extent fits the declared domain `Count`. A failed check
traps without publishing a result.

A raw read takes its numeric domain from ordinary type constraints. In a
function returning `Value`, both `return input[index];` and
`n := input[index]; return n;` check the element against `Value`.
In `total += input[index];` the element must fit the domain of `total`
before addition. In `input.len < end` the length must fit the domain of
`end`. This rule also applies to packed byte reads, host words and lengths,
and private resident words. A signed destination requires the unsigned
value to fit its signed carrier. A typed field keeps its declared type.

The raw bits supply no default domain. If no use determines one, add an
annotation or a conversion. For example, `input[index] == 0` needs a
domain such as `Value(input[index]) == 0`. The index and the count of a
shift have independent types. Keep an explicit conversion when a narrower
check is needed before widening, as in `Wide(Digit(input[index]))`.
[Byte cases](../tests/component/test_byte_values.py) ·
[Word cases](../tests/component/test_word_values.py)

<a id="s-library-020"></a>
**S-LIBRARY-020 - Checked byte stores.** In the normal development profile
`input[index] = value;` MAY write through an incoming built-in
`edit input:Bytes`, including one received as a window. The rule applies
only to that type and mode. A read-only view, word span, nominal type or host
carrier cannot satisfy the assignment. The raw and internal profiles cannot
grant this access.

1. Evaluate the index once, check its numeric domain and save it. If this
   evaluation traps, the value expression is skipped.
2. Evaluate the value once, check its numeric domain and save it.
3. Execute Core `bytes.store` with the saved operands. Check the index
   against the selected extent and the value against `0..255`. Write the
   destination byte only if both checks pass.

A position literal must fit an unsigned word. A value literal MUST fit
`0..255`. Other expressions MUST have their own numeric domains, which may
be wider than a byte. The destination only supplies context for a literal.
Boolean and compound operands are rejected.

The timing of the bounds check matters if computing the value writes to
the buffer. Those writes survive even if the final store traps. The
failed store itself writes no byte and publishes no result. An earlier
scalar read keeps its saved value. A provider's explicit `Result` refusal
follows its own recoverable contract.
[Store contract](../tests/libraries/byte-stores/CONTRACT.md) · [26 independent cases](../tests/libraries/byte-stores/CASES.json)

#### Comparing and editing byte sequences

<a id="s-library-042"></a>
**S-LIBRARY-042 - Byte operations.** The public `std.bytes` functions
operate on the selected extent. For example, `b.fill(input[0..3], first)`
writes three bytes starting at index zero. The caller can then pass
`input[0..3]` and `input[3..6]` to `b.equal` for a read-only comparison.
[Module](../std/bytes.vive) · [Complete client](../tests/stdlib/bytes-comparison/application.vive)

| Function | Result and effects |
| --- | --- |
| `equal(view a:Bytes,view b:Bytes)->Bool` | True precisely when the lengths match and every corresponding byte is equal. |
| `compare(view a:Bytes,view b:Bytes)->Count` | Unsigned lexicographic order. Returns 0 for less, 1 for equal and 2 for greater. If one input is a proper prefix of the other, the shorter input is less. |
| `fill(edit input:Bytes,value:Byte)->Count` | Writes `value` to each selected byte and returns the selected length. |
| `reverse(edit input:Bytes)->Count` | Reverses the selected bytes in place and returns the selected length. A singleton keeps its byte. |

For the two comparisons, the module MAY bind the private prototypes
`byte_equal(view left:Bytes,view right:Bytes)->Comparison` and
`byte_compare(view left:Bytes,view right:Bytes)->Ordering` to the Core
procedures with the same names. Each binding MUST retain both exact views
on its single ordinary exit and return a fresh word for the answer. The
declared nullary `Err` cases are unreachable with this provider. Both
queries are allocation-free. Checking a module importing `std.bytes` MUST
supply the byte-order provider even if the client only calls `fill` or
`reverse`.
[Core provider](../../core/std/byte_order.vive) · [Comparison cases](../tests/stdlib/bytes-comparison/QUALIFIED.md)

The edits use Surface byte stores. An empty window returns zero without a
store. The caller checks window bounds and the fill value's `Byte` domain
before entering the edit, so failure there preserves all previous writes.
[Edit cases](../tests/stdlib/bytes/EVIDENCE.md)

#### UTF-8 validation of borrowed bytes

`std.utf8.validate(view input:Bytes)->Validation` calls the explicitly
selected read-only Core provider. Its `Count` fields measure bytes from
the start of the selected view and span the full unsigned word range.
`Step` ranges from 0 through 3.
[Surface module](../std/utf8.vive) · [Core provider](../../core/std/utf8.vive)

| Outcome | Meaning |
| --- | --- |
| `Ok(length)` | The entire view encodes Unicode scalars. `length` is its byte length. |
| `Err(prefix,0)` | The view ends in a truncated encoding. |
| `Err(prefix,1)` | The leading byte or first continuation byte is invalid. |
| `Err(prefix,2)` or `Err(prefix,3)` | The second or third continuation byte, respectively, is invalid. |

In each error, `prefix` counts the bytes of complete encodings before the
invalid fragment. Validation rejects overlong encodings, surrogates and
values above U+10FFFF. `valid(view input:Bytes)->Bool` returns true exactly
for `Ok`. Invalid window bounds or malformed provider output trap before
either function publishes a result. These queries only check scalar
encoding. Normalization, grapheme counting and acquiring an owned string
require separate operations.
[Standalone and module cases, including the Boolean projection](../tests/libraries/utf8/README.md)

#### Searching a sorted word span

<a id="s-library-044"></a>
**S-LIBRARY-044 - Search queries.** The caller supplies words sorted in
nondecreasing unsigned order. All returned indices are relative to the
selected span. A module that imports `std.search` supplies its Core
provider when checking or exporting the module. The checker validates
imports, windows and private prototypes at their use sites.
[Surface module](../std/search.vive) · [Core provider](../../core/std/search.vive) · [S-MODULE-011](#s-module-011)

| Query | Result |
| --- | --- |
| `lower(input,key)` | First index with a value greater than or equal to `key`, or the span length if none qualifies. |
| `upper(input,key)` | First index with a value greater than `key`, or the span length if none qualifies. |
| `find(input,key)` | `Ok(lower)` for the first match, or `Err(lower)` with the insertion index. |
| `bounds(input,key)` | `Found(lower,upper)` for the half-open range of matches, or `Missing(lower,upper)` with both indices equal to the insertion index. |

An empty window has insertion index zero, even if its starting offset in
the caller's storage is nonzero. A window with invalid endpoints traps
before the search.
[Search cases](../tests/stdlib/search-provider/QUALIFIED.md)

### Word vectors

<a id="s-library-023"></a>
**S-LIBRARY-023 - The checked std.vector Source module.** A program using
[`std.vector`](../std/vector.vive) MUST include the module in its Source graph
and supply [its Core provider](../../core/std/vector_transfer.vive). The module
defines an opaque owner, `Vector`, whose finalizer is `release`. Its two
full-word domains, `Count` and `Value`, both range from 0 through
18446744073709551615. Each has its own nominal identity, as do the three
singleton domains `Done`, `Refused` and `Empty`, whose only value is zero.
Public API bounds use the decimal encoding in [S-TOOL-001](#s-tool-001).

A `view` call reads the vector. An `edit` call keeps the owner live on success
and refusal, and a `take` call transfers custody according to the declared
exit. After a successful `split_off`, the caller has **two** vectors to settle.
After a successful `append`, the caller still owns the emptied donor. The
[split client](../tests/stdlib/vector/application.vive) shows how to handle both
exits and release each live owner.

| Operation | Result | Effect |
| --- | --- | --- |
| `init(cap:Count)` | `Result[Vector,Refused]` | Create an empty owner on success. |
| `push(edit vec:Vector,item:Value)` | `Result[Done,Refused]` | Add a copy of `item` at the end, growing the backing if necessary. |
| `pop(edit vec:Vector)` | `Result[Value,Empty]` | Remove and return the last word, or report `Empty`. |
| `reserve(edit vec:Vector,additional:Count)` | `Result[Done,Refused]` | Make room for `additional` words beyond the live length. Growth may reserve spare slots. |
| `reserve_exact(edit vec:Vector,additional:Count)` | `Result[Done,Refused]` | If growth is needed, request the live length plus `additional`. |
| `shrink_to(edit vec:Vector,minimum:Count)` | `Result[Done,Refused]` | Reduce spare capacity subject to the minimum and the live length. |
| `shrink_to_fit(edit vec:Vector)` | `Result[Done,Refused]` | Request contraction to the live length. |
| `split_off(edit vec:Vector,at:Count)` | `Result[Vector,Refused]` | Keep the prefix in `vec` and return the suffix starting at `at` on success. Refusal preserves `vec`. |
| `append(edit vec:Vector,edit donor:Vector)` | `Result[Done,Refused]` | Reserve room in `vec`, then move the donor's words in order. The owners must be distinct. |
| `release(take vec:Vector)` | `Result[Done,Done]` | Consume the vector on either ordinary exit. |

The private `append_impl` binds two Core buffers under
[S-LIBRARY-021](#s-library-021). The public `append` forwards to it under
[S-LIBRARY-022](#s-library-022). Each binding preserves the declaring module's
types, finalizer and checked map of live places on each exit. These signatures
apply to Source callers. A native entry must separately satisfy
[host admission](#vc-013).

#### Reading and searching a vector

[`len`](#s-library-024) reports the number of initialized words. A valid
zero-based index is strictly below that length. [`get`](#s-library-026) copies
the word at a valid index and returns `Err(Empty(0))` otherwise. For example,
a vector holding `[7, 9, 7]` with capacity four has three readable words.
Index three is available for insertion and yields `Empty` on lookup.

<a id="s-library-025"></a>
**S-LIBRARY-025 - Checked word-vector capacity queries.**
`capacity(view vec:Vector)->Result[Count,Refused]` binds
`vector_capacity[word]`. It reports the number of element slots in the backing
allocation, including spare slots. The binding MUST satisfy
[S-LIBRARY-024](#s-library-024) with one finalized word-buffer owner, one
immutable reference retained on both exits, no additional inputs or loans, and
a scalar word or singleton result. The adapter drops its temporary reference
on both continuations before payload guards, publication or cleanup. Reading
capacity preserves the owner's custody and performs no allocation or write.

<a id="s-library-027"></a>
**S-LIBRARY-027 - Ordinary Source vector search.** The public sum
`Search { Found(Count), Missing, ReadRefused }` and its `Count` payload belong
to `std.vector`. Each search retains the caller's vector and its contents and
capacity. The query allocates no storage, and no element reference escapes.

| Query | Successful observation | Refusal |
| --- | --- | --- |
| `find(view vec:Vector,key:Value)->Search` | `Found(index)` for the first equal word, or `Missing` when the vector is empty or the scan reaches the end. | `ReadRefused` if length or an indexed read refuses. |
| `contains(view vec:Vector,key:Value)->Result[Bool,Refused]` | Map `Found` to `Ok(true)` and `Missing` to `Ok(false)`. | Map `ReadRefused` to `Err(0)`. |
| `is_empty(view vec:Vector)->Result[Bool,Refused]` | Return `Ok(length == 0)` after a successful `len`. | Forward the length refusal. |

In the example above, searching for 7 returns `Found(0)`. Searching for 8
returns `Missing` after three successful reads. The result tag distinguishes
a successful false answer from a refusal even when both payloads encode zero.

The [library implementation](../std/vector.vive) reads the length, then
scans from index zero with `while index < length`. This bound keeps the next
index representable in `Count`. Private `find_word` binds `vector_get[word]`
and lends a `FindWord` resident inside the success arm. The comparison reads
`Value(resident.value)` there, and the loan ends when the arm exits, including
early return. [Lexical resident loans](#s-loan-003) govern this path. Public
`get` uses the copying helper `vector_read_word`. The counted loop has its own
[rules](#s-iter-004) and [custody checks](#s-iter-005).

#### Editing vector elements

<a id="s-library-028"></a>
**S-LIBRARY-028 - Indexed word-vector mutations.** The bindings below keep
the same edited `Vector` on both ordinary exits. The Source caller can reuse
its scalar arguments. Core receives snapshots in the declared formal order.
An insert consumes its private item snapshot on success and retains it on
refusal. A remove may edit its private index but MUST preserve the caller's
index. Successful removals publish a fresh copied word. The adapter reconstructs
singleton payloads from their declared domains. These operations require
`edit` authority.

| Source operation | Core binding | Result and order |
| --- | --- | --- |
| `insert(edit vec:Vector,index:Count,item:Value)` | `vector_insert[word]` | `Result[Done,Refused]`. Insert before `index` or at the live end, preserving order. An index beyond the end refuses before growth. Refused growth preserves all live words. |
| `remove(edit vec:Vector,index:Count)` | `vector_remove[word]` | `Result[Value,Empty]`. Return the selected word and shift the suffix left. |
| `swap_remove(edit vec:Vector,index:Count)` | `vector_swap_remove[word]` | `Result[Value,Empty]`. Return the selected word, fill its slot from the last position and shorten the vector by one. |

Both removals return `Err(Empty(0))` for an index outside the live prefix,
including on an empty vector. For example, removing index zero from
`[4, 5, 6]` returns 4. `remove` leaves `[5, 6]` and `swap_remove` leaves
`[6, 5]`.

<a id="s-library-031"></a>
**S-LIBRARY-031 - Concrete word-vector replacement.**
`replace(edit vec:Vector,index:Count,item:Value)->Result[Value,Empty]` binds
`vector_replace_word`. At a live index it stores `item` and returns the
displaced word. Length, capacity and every other element keep their values.
An index outside the live prefix returns `Err(Empty(0))` without a write.
The helper copies the index and item into private words, performs the checked
exchange, and writes the displaced word to a fresh output only on success.
The owner and the caller's scalar inputs survive both exits. The call requires
edit authority and allocates no storage. Provider maps, vacancy checks, scalar
guards and trap cleanup still apply. The refusal guarantee covers the exchange
itself. Subsequent caller guards and effects have their own contracts.

<a id="s-library-039"></a>
**S-LIBRARY-039 - Checked vector edit verbs.** The facade MAY bind the
following operations to their checked word frames. Each returns
`Result[Done,Refused]` with the exact singleton payload `Done(0)` or
`Refused(0)`. The mapping MUST retain the original vector and scalar snapshots
on both exits. Scalar parameters match the Core names `i`, `j` and `length`.

| Operation | Core binding | Behavior |
| --- | --- | --- |
| `swap(edit vec:Vector,i:Count,j:Count)` | `vector_swap[word]` | Exchange two live words. If either index is outside the live length, refuse before mutation, preserving contents, length and capacity. |
| `clear(edit vec:Vector)` | `vector_clear[word]` | Truncate to zero and keep the backing for reuse without allocation. |
| `truncate(edit vec:Vector,length:Count)` | `vector_truncate[word]` | Drop the suffix in increasing index order. A requested length at or above the live length succeeds without mutation. |

The checked word providers for `clear` and `truncate` always take the ordinary
success exit. See [sequence operations](#vc-007) for adjacent `dedup` and
fill-based `resize`.

#### Word-vector qualification

| Contract | Recorded coverage |
| --- | --- |
| Construction, splitting and release | The [original module packet](../../surface/tests/stdlib/vector/README.md) checked all its bindings. Its [ten independent histories](../../surface/tests/stdlib/vector/CASES.json) [exercised](../../surface/tests/stdlib/vector/QUALIFIED.md) init, push, pop, split and release. Reserve, append and shrink had binding coverage in that packet. Its observer required nondecreasing resize requests. |
| Contraction | [Eight shrink histories](../../surface/tests/stdlib/vector-shrink/QUALIFIED.md) used an observer that supports contraction, including refusal, no-op, minimum, growth and trap paths. Both call modes ran at O0/O2 and O1 with ASan/UBSan. Observations include returned words, resize events and zero live blocks at cleanup. |
| Capacity | [Capacity histories](../../surface/tests/stdlib/vector-capacity/QUALIFIED.md) covered empty, reserve, spare, shrink and refusal cases with a separately pinned provider. |
| Search | [Eight search histories](../../surface/tests/stdlib/vector-find/QUALIFIED.md) include full-word keys. The [resident implementation replay](../../surface/tests/stdlib/vector-find-resident/QUALIFIED.md) reused those inputs. At its pinned revision the loop copied a word, closed the loan, then compared it. The historical graph-wide owner limit for counted loops was superseded by [per-call custody](#s-module-023). The normal provider runs left `ReadRefused` unexercised. |
| Boolean queries | The [Boolean query replay](../../surface/tests/stdlib/vector-bool-queries/QUALIFIED.md) reused the eight search inputs. Four additional scenarios with a checked length-refusal fixture covered Source, Core and Reference. Native refusal coverage remains open for that fixture. |
| Indexed changes | [Twelve mutation histories](../../surface/tests/stdlib/vector-mutations/QUALIFIED.md) checked order, query masks and scalar reuse, including growth refusal and a maximum-word index. [Eight replacement histories](../../surface/tests/stdlib/vector-replace/QUALIFIED.md) compared a concrete provider with frozen literal outcomes. |
| Swap and truncation | [Edit histories](../tests/stdlib/vector-edits/QUALIFIED.md) covered swap, refused swap, clear and reuse, truncation within and beyond the prefix, and allocation refusal. |

Each record identifies the implementation and inputs its observations cover.
Repeating a history across modes measures the same input. Maximum-word indices
exercise bounds checks. Full-size allocation, finalizer order and backing
addresses require their own evidence. These contracts concern copied words and
the named providers. Generic owning elements, escaping loans, native owner
entries, performance, size, token cost and native refinement each require
separate qualification.

### Word deques

<a id="s-library-030"></a>
**S-LIBRARY-030 - The ordinary std.deque word module.** Programs MAY use
`std.deque` to keep words in a ring and add or remove them at either end.
Include the [Surface module](../std/deque.vive) in the source graph and supply
the [Core provider](../../core/std/deque_into_iter.vive). The provider imports
the [ring operations](../../core/std/owned_deque.vive) and defines the consuming
iterator operations. The checker resolves the entire module, including when a
client uses only borrowed operations.

`Deque` is opaque. Successful `init` creates one owner with `release` as its
finalizer. The module defines `Count` and `Value` over
`0..18446744073709551615` and `Done`, `Refused` and `Empty` over `0..0`.
Each name identifies a distinct type in `std.deque`, including when a
`std.vector` type has identical bounds. Each value travels as a word.
[S-TOOL-001](#s-tool-001) specifies how tools encode large bounds as decimal
strings.

| Surface operation | Checked binding | Result |
| --- | --- | --- |
| `init(cap:Count)` | `deque_init[word]` | `Result[Deque,Refused]` |
| `len(view deq:Deque)` | `deque_len_ref[word]` | `Result[Count,Refused]` |
| `capacity(view deq:Deque)` | `deque_capacity_ref[word]` | `Result[Count,Refused]` |
| `get(view deq:Deque,index:Count)` | Private `deque_word` over `deque_get[word]` | `Result[Value,Empty]` |
| `push_front(edit deq:Deque,item:Value)` | `deque_push_front[word]` | `Result[Done,Refused]` |
| `push_back(edit deq:Deque,item:Value)` | `deque_push_back[word]` | `Result[Done,Refused]` |
| `pop_front(edit deq:Deque)` | `deque_pop_front[word]` | `Result[Value,Empty]` |
| `pop_back(edit deq:Deque)` | `deque_pop_back[word]` | `Result[Value,Empty]` |
| `release(take deq:Deque)` | `deque_drop[word]` | `Result[Done,Done]` |

`len` counts live words. `capacity` counts slots in the backing store.
For example, requesting three slots from `init` produces an empty deque
with capacity four if the allocation succeeds. Arithmetic or allocation can
refuse the request. The length and capacity queries borrow the exact
[checked carrier](#s-library-029) under the [call-scoped view](#s-library-024)
and [scalar result](#s-library-026) rules.

Indices count from the logical front, including when the ring wraps.
`get` returns `Err(Empty(0))` if `index >= len`. Otherwise its private
`deque_word` binding opens a checked `DequeWord` borrow, copies the word
and closes the borrow and adapter before returning. A later edit leaves
the saved copy intact. Push passes a private copy of `item`, so the caller
can reuse the value. Pop returns the removed word or `Err(Empty(0))` for
an empty deque. Push and pop retain the original owner on both ordinary
exits and preserve the order of existing survivors across wrap and growth.
`release` consumes the owner.

The [module qualification](../../surface/tests/stdlib/deque/QUALIFIED.md)
checks an imported client against eight independently specified histories.
The [lookup qualification](../../surface/tests/stdlib/deque-get/QUALIFIED.md)
reuses all eight inputs and expected outputs. It reads the first, last,
past-end and maximum indices and checks an empty deque. It also changes
the front to 99, reads it back and restores it while checking the saved
copy and the original drain, allocation and refusal outcomes. The direct
provider and nominal-view studies have their own revision pins. The public
API exposes operations on an opaque owner. Host entry admission and generic
borrowed results require separate contracts.

<a id="s-library-038"></a>
**S-LIBRARY-038 - Checked deque capacity reservation.** The module MAY bind
`reserve(edit deq:Deque,additional:Count)` to `deque_reserve[word]` and
`reserve_exact(edit deq:Deque,additional:Count)` to
`deque_reserve_exact[word]`. Both return `Result[Done,Refused]` and MUST
retain the original deque and the scalar snapshot on both ordinary exits.

The required capacity is `len + additional`. Both calls reject word overflow
and a required capacity above 2⁶³ before rounding or allocating. If the
existing capacity suffices, the call succeeds without allocating. For growth,
`reserve` rounds up under the ring's growth policy and `reserve_exact`
requests exactly the required capacity. Success returns `Ok(Done(0))`.
Refusal returns `Err(Refused(0))` with the original ring, capacity and
logical contents. To change the live length, use [`resize`](#vc-007).
The [reservation qualification](../tests/stdlib/deque-reserve/QUALIFIED.md)
covers wrapped growth, the exact target, a request that already fits,
arithmetic boundaries and refusal.

<a id="s-library-040"></a>
**S-LIBRARY-040 - Checked deque edit verbs.** The module MAY bind the
following indexed edits. Each binding MUST retain the original owner and
the scalar snapshots on both ordinary exits. Core matches `left`, `right`,
`index` and `item` by name.

| Surface operation | Checked binding | Result and behavior |
| --- | --- | --- |
| `swap(edit deq:Deque,left:Count,right:Count)` | `deque_swap[word]` | `Result[Done,Refused]`. Validate both indices against the live length before writing. Exchange the two words without allocating or moving the head. Equal live indices succeed. |
| `insert(edit deq:Deque,index:Count,item:Value)` | `deque_insert[word]` | `Result[Done,Refused]`. Insert at any index through the live end. An index above the length refuses before growth or movement. Refusal preserves the item and deque. |
| `remove(edit deq:Deque,index:Count)` | `deque_remove[word]` | `Result[Value,Empty]`. Return the removed word or `Err(Empty(0))` for a missing index. Shift the gap toward the nearer end to preserve order. Moving the prefix advances the head. |

The [indexed edit qualification](../tests/stdlib/deque-edits/QUALIFIED.md)
covers swaps, both removal branches, accepted and refused insertions,
composed edits and guard failures.

<a id="s-library-041"></a>
**S-LIBRARY-041 - Checked deque remainder verbs.** The module MAY bind
the following operations. Each binding MUST retain the original deque and
the scalar snapshots on both ordinary exits. A successful swap removal
publishes the displaced word as a fresh value.

| Surface operation | Checked binding | Result and behavior |
| --- | --- | --- |
| `rotate_left(edit deq:Deque,count:Count)` | `deque_rotate_left[word]` | `Result[Done,Refused]`. Move the first `count` words to the back in order. |
| `rotate_right(edit deq:Deque,count:Count)` | `deque_rotate_right[word]` | `Result[Done,Refused]`. Move the last `count` words to the front in order. |
| `make_contiguous(edit deq:Deque)` | `deque_make_contiguous[word]` | `Result[Done,Refused]`. Arrange the live words in one physical run in place, preserving their logical order. |
| `swap_remove_front(edit deq:Deque,index:Count)` | `deque_swap_remove_front[word]` | `Result[Value,Empty]`. Swap the selected word with the front and pop the front. |
| `swap_remove_back(edit deq:Deque,index:Count)` | `deque_swap_remove_back[word]` | `Result[Value,Empty]`. Swap the selected word with the back and pop the back. |
| `truncate(edit deq:Deque,length:Count)` | `deque_truncate[word]` | `Result[Done,Refused]`. Drop the suffix without moving the prefix. A requested length at or above the current length succeeds with the original contents. |
| `clear(edit deq:Deque)` | `deque_clear[word]` | `Result[Done,Refused]`. Truncate to zero, reset the head and retain the backing store. |

Both rotations refuse `count > len` before mutation. On a full ring, rotation
only moves the head. Swap removal returns `Err(Empty(0))` if the index is
outside the live range. Use [`remove`](#s-library-040) when survivor order
matters. The checked word bindings for `make_contiguous` and `clear` have
unreachable ordinary refusal arms. These edits use the existing provider
and ABI, with no public loan. The [ring edit qualification](../tests/stdlib/deque-remainder/QUALIFIED.md)
covers rotation, swap removal, contiguity, truncation, clearing and refusal.

#### Borrowed word-deque iteration

`std.deque.iter(view deq:Deque)` and `range(view deq:Deque,start:Count,stop:Count)`
return `Result[Iter,Refused]`. Use `iter` for the whole deque or `range` for
the half-open interval `[start, stop)`. A range refuses when `start > stop`
or `stop > len`. Acquisition borrows the deque without allocating. Match the
result directly and use the cursor within the `Ok` arm.

| Operation inside the acquisition arm | Result | Effect |
| --- | --- | --- |
| `iter_len(view deq:Deque,edit iter:Iter)` | `Result[Count,Refused]` | Count unvisited words without advancing. |
| `iter_next(view deq:Deque,edit iter:Iter)` | `Result[Value,Empty]` | Copy the first unvisited word and advance the front. |
| `iter_next_back(view deq:Deque,edit iter:Iter)` | `Result[Value,Empty]` | Copy the last unvisited word and retreat the back. |

Both ends share one unvisited interval, including across ring wrap. At
exhaustion either step returns `Err(Empty(0))` and leaves both the cursor
and deque in place. Returned words are independent copies.

The cursor is anchored to the exact deque that issued it. During the arm,
the caller may view that deque and must defer editing or taking it until
the loan closes. Another deque with identical contents cannot supply the
anchor. The cursor cannot be rebound, stored or returned. Ordinary arm
exit closes the loan even before exhaustion, with no explicit close or
consuming finalizer. The caller regains access and still owns the deque,
which it must settle on ordinary return.

The [frozen Source histories](../tests/stdlib/deque-iter/QUALIFIED.md) and
[Linux native replay](../tests/stdlib/deque-iter/NATIVE.md) cover a wrapped
word ring, mixed ends, exhaustion, reacquisition and parent reuse after
early close. Invalid ranges and an empty parent were outside the native
replay. This interface exposes a lexical cursor and copied words. Generic
element references and freestanding native cursors need separate bindings.

#### Owning word-deque traversal

Use `drain` to remove a range and recover the surviving deque, or
`into_iter` to consume the entire ring. Both constructors take the deque
without allocating. Success transfers the backing store to the returned
owner. The refusal contract returns the original deque in `Err`. Rebind
and settle the owner returned by the selected arm.

| Operation | Result | Effect |
| --- | --- | --- |
| `drain(take deq:Deque,first:Count,stop:Count)` | `Result[Drain,Deque]` | Select `[first, stop)`. If `first > stop` or `stop > len`, return the original deque. |
| `drain_len(view drain:Drain)` | `Result[Count,Refused]` | Count unread words in the selected interval. |
| `drain_next(edit drain:Drain)` | `Result[Value,Empty]` | Remove the first unread word. |
| `drain_next_back(edit drain:Drain)` | `Result[Value,Empty]` | Remove the last unread word. |
| `drain_finish_empty(take drain:Drain)` | `Result[Deque,Drain]` | After exhaustion, return the ordered survivors on the original backing. While words remain, return the original drain. |
| `release_drain(take drain:Drain)` | `Result[Done,Done]` | Finalize the drain and destroy the backing, including survivors outside the selected range. |
| `into_iter(take deq:Deque)` | `Result[IntoIter,Deque]` | Move the whole ring into the iterator. The current word provider always takes the success exit. |
| `into_len(edit iter:IntoIter)` | `Result[Count,Refused]` | Count remaining words. |
| `into_next(edit iter:IntoIter)` | `Result[Value,Empty]` | Remove the first remaining word. |
| `into_next_back(edit iter:IntoIter)` | `Result[Value,Empty]` | Remove the last remaining word. |
| `release_into(take iter:IntoIter)` | `Result[Done,Done]` | Finalize the iterator, discard unread words and release the backing. |

Both step directions use the same unread interval. At exhaustion either
returns `Err(Empty(0))` without advancing. The iterator or drain still
owns the backing. To keep the survivors, finish an exhausted drain with
`drain_finish_empty` and settle the returned deque. The two release
operations destroy the backing.

The [range-drain replay](../tests/stdlib/deque-drain/QUALIFIED.md#maintained-native-replay-2026-11-23)
includes refusal to finish a partial drain followed by release. The
[consuming-iterator replay](../tests/stdlib/deque-into/NATIVE.md) includes
early release and confirms that allocation denial has no effect during
conversion. These histories cover the word facade. Disposal of generic
elements requires its own evidence.

### Binding collections to Core

A collection call has two contracts. The Surface signature identifies the
resource and the access the caller grants. The selected Core procedure
determines which physical places must be live at entry, on success and on
refusal. The binder checks that the two agree. A *carrier* is the Core
type that holds a Surface value. Two Surface resources can share a carrier
and still have distinct types and finalizers. Each live owner has a *duty*
that identifies the particular binding whose caller must eventually settle it.
[Owner transitions](#s-owner-002) · [Retained and taking inputs](#s-owner-004)

| To implement | Surface parameters | Core places at the call |
| --- | --- | --- |
| [Read the length](#s-library-024) | `view vec:Vector` | One shared reference to the vector. |
| [Copy one element](#s-library-026) | `view vec:Vector,index:Count` | A shared reference and a separate index word. Only a successful read produces a value word. |
| [Query an opaque deque](#s-library-029) | `view deq:Deque` | A shared reference to the exact deque type selected from the Core catalog. |
| [Append one vector to another](#s-library-021) | `edit vec:Vector,edit donor:Vector` | Both buffers are live before the call and on each exit. |
| [Expose append through a module](#s-library-022) | The wrapper forwards both `edit` parameters. | The defining module selects the provider. Each forwarding call preserves the two original bindings. |

#### Reading a collection through a shared reference

<a id="s-library-024"></a>
**S-LIBRARY-024 - Call-scoped immutable resource queries.** A query
MAY take one `view` of an ordinary resource with a finalizer and return
a `Result` with scalar payloads. For example, the vector module binds
`len(view vec:Vector)->Result[Count,Refused] = vector_len[word]`.
A successful call returns the live element count in the module's `Count`
domain. The caller keeps the vector on either exit. Its finalizer is still
the caller's responsibility. [Capacity](#s-library-025) · [Indexed read](#s-library-026)

The binder MUST derive the carrier from the exact Surface resource and
finalizer. The original query takes a word buffer through a single
immutable Core reference. The reference MUST be live on entry and on
both exits. The frame must be free of loan, alternate-origin and
paired-origin metadata. In the length query every other formal starts
vacant. Each exit selects one freshly initialized word or reconstructs
the sole member of its declared singleton domain. The indexed query
below also accepts scalar inputs. S-LIBRARY-029 covers opaque named
carriers. Stored variants and transfers of ownership use their own
bindings.

When the argument is an owned place, lowering opens a temporary
immutable reference using `ref.local`. It MUST drop that temporary
on **both** ordinary exits before checking payload ranges, publishing a
result, editing the owner or running cleanup. If the caller already
holds the required view, lowering reuses the view for the call and
preserves its enclosing lifetime. The temporary is private to the call.
A Surface function can forward its incoming `view` to another reader.
Forwarding it to an `edit` or `take` parameter is forbidden, even under
a different local name. The emitted Core must pass Core admission,
including its loan, effect and grant checks.
[View lowering](../../core/Vive/Surface/Ownership/Lower.lean)

The [resource-view qualification](../../surface/tests/stdlib/vector-views/QUALIFIED.md)
covers the length query and its read-only enforcement. The earlier split
and shrink studies exercised other calls. The lifetime rule above covers
ordinary exits. Global purity, callee faults and native transport of an
owner require separate evidence.

<a id="s-library-026"></a>
**S-LIBRARY-026 - Nonescaping indexed word reads.**
`get(view vec:Vector,index:Count)->Result[Value,Empty] = vector_read_word`
returns a copy of the word at a live index. The Core helper borrows the
element, copies its word and closes the element loan before returning.
For `index >= len(vec)`, including an index inside spare capacity, the
call returns `Err(Empty(0))` without opening an element loan. Both paths
preserve the vector and use its existing allocation. A saved `Value`
remains valid after the vector changes.

The query uses the single resource reference from S-LIBRARY-024. Additional
parameters MUST be scalars in value mode. Each maps by exact name to one
incoming Core word retained on both exits. Every checked input MUST be
mapped exactly once, and the frame must satisfy the same origin and
vacant-output rules as the length query. The parameter order in the
Core call follows the checked declaration. The plan's `ownerViews`
contains only the physical reference index. Scalar inputs use private
word snapshots. The plan query omits `ownerViews` when the list is
empty. Inputs that require another owner, a composite value or another
view, and results that carry an owner or borrow, need a different
binding. The [indexed-read qualification](../../surface/tests/stdlib/vector-get/QUALIFIED.md)
records the checked headers, independent expected values and observations
from emitted Core, Reference and native execution.

<a id="s-library-029"></a>
**S-LIBRARY-029 - Immutable queries over ordinary nominal resources.**
The same query can read a resource such as `Deque<word>` when its
catalog declaration is opaque and ordinary. The binder MUST check the
declaration's arity and require every type argument to be `word`.
Host-owned, constructible, anchored and paired declarations are excluded.
This check also applies when a carrier mapping has been supplied in advance.
The checked reference MUST point to the exact carrier. S-LIBRARY-024
and S-LIBRARY-026 govern its lifetime, scalar inputs and result.

For instance, two modules may each declare an opaque resource whose
representation is `Deque<word>`. Their declarations, finalizers and
live duties remain distinct. A query in one module requires the
resource named in its signature and respects the defining module's
visibility. The caller receives a scalar, and the resource fields stay
private. The binder validates the catalog entry and Core checks the
lowered procedure. The [nominal-view qualification](../../surface/tests/resources/nominal-views/QUALIFIED.md)
covers eight independent histories using deque construction, release,
length and capacity. It records the catalog review separately from
the runtime observations.

#### Editing two collections in one call

<a id="s-library-021"></a>
**S-LIBRARY-021 - Two retained word-collection calls.** A private
provider may accept two ordinary synchronous resources with finalizers,
both in `edit` mode. For example, `vector_append[word]` takes the
destination `vec` and the source `donor`. Both vectors stay live on
success and on refusal. The provider defines what happens to their
contents. In this binding each arm of the Surface `Result` is a numeric
singleton, so the caller reconstructs its payload from the selected
exit. The Surface effect set is empty.

The binder MUST instantiate the actual checked Core procedure. For
this pair the frame has exactly two incoming word buffers, each retained
on both exits, without additional inputs, outputs or loan dependencies.
Since both carriers have the same type, each Surface parameter MUST
match the name and type of a distinct Core formal. A reversed Surface
declaration preserves Surface argument evaluation order. The binder
puts the resulting places in Core formal order. Single-owner bindings
can select the unique matching carrier directly.
[Provider binding](../../core/Vive/Surface/Provider/Prepare.lean)

After evaluating the arguments, the ownership checker resolves each
name to a live duty. The two duties MUST be distinct and have the
declared Surface types, finalizers and edit authority. For example,
`append(vec,vec)` fails this check. A second name for the same duty
also fails. Editing leaves both duties in their original positions in
the caller's cleanup order. Local `keep` and `replace` policies continue
to apply, with cleanup in reverse acquisition order on ordinary and
raw trap paths. Disjoint backing storage supplied by foreign code
remains a condition at the foreign boundary.
[Ownership at a call](../../core/Vive/Surface/Ownership/Check.lean)

The first pair profile accepted two locally owned names with no staged
operands. S-LIBRARY-022 first qualified forwarding of retained inputs.
The current composition rule checks the actual modes and duties at
each call, including calls through wrappers. [S-MODULE-023](#s-module-023)

The original pair study records the checked frame separately from
collection results and cleanup. [Proposal](../../surface/tests/collections/retained-pair/PROPOSAL.md) ·
[Checked frames](../../surface/tests/collections/retained-pair/CHECKED-FRAMES.json) ·
[Manual cases](../../surface/tests/collections/retained-pair/CASES.json) ·
[Refusals](../../surface/tests/collections/retained-pair/FENCES.json) ·
[Qualification](../../surface/tests/collections/retained-pair/QUALIFIED.md)

<a id="s-library-022"></a>
**S-LIBRARY-022 - Strict checked retained-pair Surface forwarders.**
A module can expose a private provider through a public wrapper. In
the vector module the wrapper preserves the two `edit` parameters and
the exact singleton domains of the provider's result.

```vive
append_impl(edit vec:Vector,edit donor:Vector)->Result[Done,Refused] = vector_append[word];
pub append(edit vec:Vector,edit donor:Vector)->Result[Done,Refused] {
  return append_impl(vec,donor);
}
```

Each argument resolves to a distinct original formal. A permutation
must satisfy the target's parameter types. Public signatures require
public resources and domains. For a module imported as `bag`, the
shorthand `pub append = bag.append();` forwards through the immediate
target with distinct generated parameters. The defining module retains
the provider binding. Native export also requires an admitted layout
for the selected entry. A Surface-only signature yields `S_ENTRY`.
[Wrapper and re-export example](../tests/collections/retained-forwarders/alias/bridge.vive)

The original strict profile required a single direct return-call with
two `edit` formals and empty declared and inferred Surface effects.
Certification followed checked calls back to a prepared private
provider, processing each reverse edge once. Only the certified call
site could forward two retained resource parameters. Prototypes,
cycles without a provider and additional statements were outside that
profile. [S-MODULE-023](#s-module-023) supersedes the historical
body and caller limits. Wrapper authors must still supply both
distinct live bindings with the target's exact types and modes.

The direct, wrapper and alias routes reused the same ten literal
histories. Their reports describe results for those three compositions
of one case set. [Original forwarding contract](../../surface/tests/collections/retained-forwarders/PROPOSAL.md) ·
[Reused cases](../../surface/tests/collections/retained-forwarders/CASE-REF.json) ·
[Refusals](../../surface/tests/collections/retained-forwarders/FENCES.json) ·
[Qualification](../../surface/tests/collections/retained-forwarders/QUALIFIED.md)

### Word hash maps

[std.hashmap](../std/hashmap.vive) stores unsigned word keys and values. Use
`insert` to keep the first value for a key or `upsert` to replace it.
`get` copies the stored value. `remove` also deletes the entry. To recover
the stored key along with its value, use [entry removal](#s-library-043).
The [example client](../tests/stdlib/hashmap-upsert/application.vive) checks
the stored value after each of a duplicate insertion and a replacement.

<a id="s-library-032"></a>
**S-LIBRARY-032 - Map ownership and basic operations.** `Count`, `Key` and
`Value` each span `0..18446744073709551615`. `Inserted` spans `0..1`.
`Done` and `Refused` each contain only zero. Each type keeps its identity
from the declaring module. The opaque `Map` owns its backing and names
`release` as its finalizer.

The Surface module MAY bind the [Core map procedures](../../core/std/owned_hash_map.vive)
at `[word,word]`. This table gives the public signatures and the selected
procedures before specialization.

| Surface operation | Core procedure | Result and effect |
| --- | --- | --- |
| `init(reserve:Count)` | `map_init` | `Result[Map,Refused]`. Requests room for at least `reserve` entries. Only success publishes an owner. |
| `len(view map:Map)` | `map_len` | `Result[Count,Refused]`. Returns the number of stored entries. |
| `capacity(view map:Map)` | `map_capacity_ref` | `Result[Count,Refused]`. Returns the number of entries the backing can hold before growth. |
| `insert(edit map:Map,key:Key,value:Value)` | `map_insert` | `Result[Inserted,Refused]`. A new key returns `Ok(Inserted(1))`. A duplicate returns `Ok(Inserted(0))` and keeps the stored pair. |
| `get(view map:Map,key:Key)` | `map_get` through private `map_word` | `Result[Value,Empty]`. A hit copies the value out of the borrowed cell. A miss returns `Err(Empty(0))`. |
| `release(take map:Map)` | `map_drop` | `Result[Done,Done]`. Consumes the owner. |

An `edit` binding MUST retain the caller's exact map on both ordinary
exits. It snapshots each scalar argument so the caller can reuse the
original. If insertion requires growth and growth is refused, the map
retains its entries. The binding publishes only declared result payloads.
A physical input word retained on return stays an input. Nominal identity,
the selected finalizer, the checked representation and disposal of temporary
references MUST match the provider contract. These bindings expose owners
within Surface. Their signatures confer no native owner ABI.

The [five original map histories](../../surface/tests/stdlib/hashmap/QUALIFIED.md)
cover insertion, duplicate status, capacity, scalar snapshots and allocation
refusal. The original client checked the duplicate's status only.
The [upsert client](../tests/stdlib/hashmap-upsert/QUALIFIED.md) reads the
value after the duplicate.

<a id="s-library-034"></a>
**S-LIBRARY-034 - Insert or replace.**
`upsert(edit map:Map,key:Key,value:Value)->Result[Done,Refused]` MAY bind
`map_put[word,word]`. For a present key, it replaces the value in place,
preserving length and capacity without allocating. For an absent key, it
inserts one entry under the same growth policy as `insert`. Both successes
return `Ok(Done(0))`. Refusal returns `Err(Refused(0))` and preserves the
original contents. Both exits MUST retain the map and the key and value
snapshots. [Insertion and replacement cases](../tests/stdlib/hashmap-upsert/QUALIFIED.md)

<a id="s-library-035"></a>
**S-LIBRARY-035 - Membership and emptiness.**
`contains(edit map:Map,key:Key)` MAY bind `map_contains[word,word]`. The
Core probe requires editable access and MUST retain the map and the key
snapshot. The result is `Bool(1)` for a present key and `Bool(0)` for a
miss. `is_empty(view map:Map)` MAY bind `map_is_empty[word,word]`. It MUST
retain the view and returns true when the map holds zero entries. Both
queries return `Result[Bool,Refused]` without allocating. As with `len`
and `capacity`, only the `Ok` exit is reachable for these providers.
The declared error payload is `Refused(0)`.
[Membership cases](../tests/stdlib/hashmap-membership/QUALIFIED.md) ·
[Probe placement by revision](../tests/stdlib/hashmap-membership/QUALIFIED.md#placement-correction-2026-11-23)

#### Removing map entries

<a id="s-library-033"></a>
**S-LIBRARY-033 - Remove and return a value.**
`remove(edit map:Map,key:Key)->Result[Value,Empty]` MAY bind
`map_remove[word,word]`. On a hit it deletes one entry, keeps all
remaining keys reachable and returns the removed value. A stored zero
returns `Ok(Value(0))`. A miss returns `Err(Empty(0))` and preserves the
contents. Both exits MUST retain the map and key snapshot. Removal keeps
the usable capacity and requires no allocation.
[Removal cases](../tests/stdlib/hashmap-remove/QUALIFIED.md) ·
[Earlier probe placement](../tests/stdlib/hashmap-remove/QUALIFIED.md#placement-correction-2026-11-23) ·
[Wrapped probes with the revised provider](../tests/stdlib/hashmap-remove-entry/QUALIFIED.md#placement-correction-2026-11-23)

<a id="s-library-043"></a>
**S-LIBRARY-043 - Remove and return a pair.** The named outcome
`Removal` declares `Ok(Key,Value)` first and `Err(Empty)` second.
`remove_entry(edit map:Map,query:Key)->Removal` MAY bind
`map_remove_entry[word,word]`, passing a retained `ref<word>` to a
separate snapshot of the query with no outstanding loans.
`take_entry(edit map:Map,key:Key)->Removal` MAY bind
`map_take_entry[word,word]`, passing the query word directly.
A hit MUST publish two fresh words in formal order, the stored key
followed by its value. A miss returns `Err(Empty(0))`. Both procedures
retain the map and scalar snapshots on both exits and require no allocation.
[Pair removal cases](../tests/stdlib/hashmap-remove-entry/QUALIFIED.md)

An explicit provider binding that retains an owner can receive several
numeric arguments alongside views. Bind the exact formal names and give
each numeric reference its own snapshot. On either exit, release every
temporary reference and snapshot before resuming the caller.

#### Managing map capacity

<a id="s-library-036"></a>
**S-LIBRARY-036 - Reserve or shrink.** Capacity counts usable entries.
The Core provider allows six entries in eight buckets and doubles the
bucket count for larger tables. A request can fail even when its argument
fits `Count`.

| Surface operation | Permitted Core binding | Requested capacity |
| --- | --- | --- |
| `reserve(edit map:Map,additional:Count)` | `map_reserve[word,word]` | Room for the current entries plus `additional`. Overflow refuses. |
| `shrink_to(edit map:Map,minimum:Count)` | `map_shrink_to[word,word]` | If the current capacity exceeds `minimum`, shrink toward the larger of the current length and `minimum`. Otherwise retain the backing. |
| `shrink_to_fit(edit map:Map)` | `map_shrink_to_fit[word,word]` | Shrink toward the current length. An empty map can release its backing. |

Each operation returns `Result[Done,Refused]` and MUST retain the exact map
and any scalar snapshot on both exits. A nonempty backing has at least
eight buckets. If the selected bucket count equals the current count,
the provider keeps the backing without allocating. A resize preserves
all entries through rehashing. Success returns `Ok(Done(0))`. Refusal
returns `Err(Refused(0))` and keeps both contents and capacity.
[Growth, shrink and refusal cases](../tests/stdlib/hashmap-capacity/QUALIFIED.md)

<a id="s-library-037"></a>
**S-LIBRARY-037 - Clear for reuse.**
`clear(edit map:Map)->Result[Done,Refused]` MAY bind
`map_clear[word,word]`. It removes every entry and MUST retain the exact
map, its backing and its usable capacity. Clearing requires no allocation.
The only reachable ordinary result is `Ok(Done(0))`. The declared error
payload is `Refused(0)`. [Clear and reuse cases](../tests/stdlib/hashmap-clearing/QUALIFIED.md)

#### Owning word-map resource operations

`drain` and `into_iter` transfer the whole map and its backing to a new
owner without allocating. Their declared refusal would return the map.
Only success is reachable for the concrete constructors. The caller must
settle the returned owner even when it reads zero entries.

| Public operation | Ordinary result | Effect |
| --- | --- | --- |
| `drain(take map:Map)` | `Result[Drain,Map]` | Transfer ownership to a drain. |
| `drain_len(view drain:Drain)` | `Result[Count,Refused]` | Read the remaining count. |
| `drain_finish_empty(take drain:Drain)` | `Result[Map,Drain]` | Recover an empty map with its original capacity. For a nonempty drain, refusal returns the drain intact. |
| `release_drain(take drain:Drain)` | `Result[Done,Done]` | Dispose of remaining entries and release the backing. |
| `into_iter(take map:Map)` | `Result[MapInto,Map]` | Transfer ownership to a consuming iterator. |
| `into_len(edit iter:MapInto)` | `Result[Count,Refused]` | Read the remaining count without advancing. |
| `release_into(take iter:MapInto)` | `Result[Done,Done]` | Dispose of remaining entries and release the backing. |

The public word module has no operation for advancing either owner. To
recover a map through `drain_finish_empty`, empty it **before** calling
`drain`. For example, `clear` removes the entries and retains the capacity.
The [public allocator replay](../tests/stdlib/HASH-NATIVE.md#results)
checks both owners. The [private pair replay](../tests/stdlib/hashmap-pair/QUALIFIED.md)
binds `drain_next` and `into_next` inside the defining module for testing.
For a public interface with typed pair operations, see
[typed std.map](../../core/std/map.md).

#### Checking map provider requirements

Under [S-LIBRARY-032](#s-library-032), provider selection MUST preserve
word arity, parameter order and float-family restrictions, and MUST
reject an unbound key parameter. To discharge a key bound, Core checks
the required property on the concrete word substitution. Only an
unconditional property on a known parameter whose actual word type
passes this check MAY be removed. Conditional disposal, methods,
bindings, selected calls and nominal obligations MUST remain represented.
Selected calls retain their own obligations and keep private goals opaque.

A saved checked declaration MUST decode the requirements it carries,
including supported properties, bindings, opaque selected calls and
disposal required on fault. Unknown kinds, unknown fields and malformed
types reject the entry. Malformed data MUST NOT erase obligations.
Where older declarations omit explanatory metadata, explicit defaults
stand in for the missing metadata. Exact source origins require the
original source. Decoding is a trusted step and Core still checks the
selected declaration.

### Borrowing host records

A value function can inspect a record owned by its caller during a synchronous call. Declare the input as `view row:host Row`. The selected Core provider supplies the schema for `Row`, and the caller keeps its backing storage valid for the call. Each expression starts from the incoming record and follows the fields written in the source. To select a child once for several expressions, bind a [leading capture](#s-library-010).

| What the function needs | Expression | Rule |
| --- | --- | --- |
| Pass the original record to a helper | `ordering_host(order, index)` | [Host parameters](#s-library-005) |
| Read a word or Bool | `Count(row.value)`, `row.ready` | [Scalar fields](#s-library-006) |
| Follow fields through another record | `Count(row.primary.value)` | [Nested paths](#s-library-007) |
| Read a slice length or an indexed field | `Length(order.conditions.len)`, `order.conditions[i].desc` | [Slices](#s-library-008) |
| Compare borrowed text | `order.conditions[i].fields[0] == index.fields[j].name` | [Text equality](#s-library-009) |
| Retain a child record or slice for this call | `view rows := store.rows;`, `view row := store.rows[i];` | [Field captures](#s-library-010), [indexed captures](#s-library-011) |
| Bind several provider getters to one result type | `core {host_order_count,host_index_count}->CountRead;` | [Private projection groups](#s-catalog-001) |

<a id="s-library-005"></a>
#### S-LIBRARY-005 - Declaring a synchronous host input

In a value function, `host Record` names the provider's public record. The keyword `host` has this meaning in a type expression. An ordinary Surface domain named `Record` has its own identity. Public functions and private helpers with authored parameter lists MUST spell out both `view` and the host type. A [private projection group](#s-catalog-001) may derive a bodyless signature from the checked provider.

A helper argument MUST name the original incoming host binding. The same call may carry byte views, word views and resources under the selected declaration's modes and aliasing rules. The host record stays with its caller throughout the call. This profile excludes host construction, inference of a host parameter from its callers, ordinary local storage, rebinding, returns and outcome payloads containing the record.

A private prototype may bind a provider procedure of the same name and return a named scalar outcome. In the following declaration, `ordering_host` takes two borrowed roots and produces a `Code` on either exit.

```vive
pub domain Code = 0..2;
pub sum Reply { Err(Code), Ok(Code) }
ordering_host(view order:host Order, view index:host Index)->Reply;
pub run(view order:host Order, view index:host Index)->Reply {
  return ordering_host(order, index);
}
```

Each host parameter MUST match the checked formal's name and nominal type. The formal MUST have `valueInput: true`, be live on entry and on both ordinary exits, and have no loan or paired origin. Other inputs and selected outputs in this prototype are words. On each exit the caller preserves the selected words in payload order and checks their declared domains, even for a discarded result. A success carrying zero produces `Ok(0)`. On refusal the caller captures the retained error word before publishing `Err`. Tag numbers follow the order of the alternatives in the sum declaration.

**Schema requirements.** The checker follows every record reachable from the root. Each MUST be nongeneric with its complete public fields and the JSON Boolean `hostView: true`. A missing, false or malformed marker fails this check. The field types are Core word, Bool, text, host records and read-only slices of text or host records. Declaration order matters for both fields and provider procedures. A field read requires the incoming binding and its exact checked schema. A matching layout, an opaque name or a metadata flag such as `constructible` alone grants neither construction nor field access. The checker relies on the provider for the authenticity of the reply.

The public API describes the parameter using `{"host":"Record"}` and its access mode. Its `hosts` catalogue contains every public host schema reachable from the returned signatures. These schemas contribute to the portable fingerprint, which excludes private provider bodies and absolute paths. A selected context carries the schemas that its signatures need. A full-source context carries every host schema advertised by its files. Provider-bound edit revisions also identify the source closure and the selected provider, so retargeting an equivalent interface changes the edit revision.

**Calling from Rust.** Use `emit-core-export` to emit the callable procedure, check the linked Core program, then select its entry with `nativeC bind-rust`. Lowering passes the borrowed roots in typed Core `val` slots. Their backing records stay with the caller. Even an unused root needs its schema import. Standalone emission, execution, builds and grouped C exports reject an entry with these host inputs before publishing an artifact.

The safe Rust binding requires a worker that can return without faults or scheduler banks. It rejects a provider allocator and reachable external, indirect or ambient leaves, even with a grant. For a C provider that needs a grant, a [Rust companion for a C value root](../../core/spec/SPEC.md#returning-a-c-struct) exposes an unsafe call under its own admission rules.

The [Rust return type](../../core/spec/SPEC.md#borrowing-application-records-from-rust) follows the fresh result slots live on each Core exit. In the [ordering example](../tests/host-ordering/algorithm/source.vive), the generated `evaluate` returns `Option<(u64, u64)>`. An ordinary Surface `Reply` produces `Some((tag, code))`, with tag 0 for `Err` and tag 1 for `Ok` in declaration order. A trap takes the Core refusal exit with no fresh results and produces `None`.

<a id="s-library-006"></a>
#### S-LIBRARY-006 - Reading a word or Bool field

A public word field requires a [determined numeric domain](#s-library-018). Both `Count(row.value)` and `value:Count := row.value;` check the bounds of `Count` at the read site. The raw word supplies neither a default domain nor a range or length contract. A public Bool field already has type `Bool` and follows the usual Bool conversion rules.

```vive
pub domain Count = 2..17;
pub domain Total = 0..63;
pub read(view row:host Row)->Total {
  value := Count(row.value);
  if row.ready { return Total(value) + 1; }
  return Total(value);
}
```

Here the guard on `row.value` runs before the read of `row.ready`. If the value falls outside `2..17`, the function traps before reading `ready`. Otherwise `value` holds the checked scalar for either branch. The checker resolves each field against the original nominal binding and the provider's current public schema. It rejects unknown fields, non-scalar leaves in scalar expressions, host aliases in ordinary locals and writes to borrowed fields. Copyable Surface records follow their own rules.

Both callable strategies lower a field read to Core `field`. A word read is followed by its interval guard. A Bool read uses a vacant typed temporary, converts it with `bool-word`, then clears the temporary. Each written occurrence performs its own read and guard. Skipped branches perform neither. Rust getters may have observable effects or return different values across calls. The [field tests](../tests/host-fields/README.md) record static Reference results, safe Rust results, raw carriers and native callback histories. Callback traces describe getter calls. Physical loads and performance require separate measurements.

<a id="s-library-007"></a>
#### S-LIBRARY-007 - Following nested record fields

A path may follow any finite sequence of public host-record fields from an incoming root. Every intermediate MUST have the exact host-record type required by the next step. A scalar ends the path. Word and Bool leaves follow [the scalar field rules](#s-library-006). The intermediate records are temporary handles. Their use is restricted to following the path or selecting a [leading capture](#s-library-010). Storing, returning, rebinding, packing or passing an intermediate to a helper is outside this profile.

```vive
pub domain Count = 2..17;
pub domain Wide = 0..63;
pub read(view row:host Root)->Wide {
  first := Count(row.primary.value);
  if row.primary.ready { return Wide(first) + 1; }
  return Wide(first);
}
```

The first expression reads `primary`, reads its `value`, then checks `Count`. If the guard succeeds, the condition reads `primary` again before reading `ready`. The second getter may select a different child. The scalar `first` still holds the result of the first read. This evaluation order also applies to repeated or skipped paths.

For each intermediate, lowering creates a vacant Core local of the exact record type. After the leaf read, it clears the Bool temporary if present, then clears the intermediate handles in reverse order before a numeric guard can trap. Clearing a handle ends local access and leaves the incoming root and its backing live. Core checks the typed operations. The Rust adapter requires each borrowed child to remain valid for the call.

Count the finite path before allocating its descriptor or temporary slots. It checks every field and conversion against the reachable schemas. A complete recursive schema can authorize a finite path without expanding a recursive layout by value. Missing schema information fails admission. The [path tests](../tests/host-fields/paths/README.md) distinguish shared one-hop cases, asymmetric and deeper paths, and native callback traces for both lowering strategies. The recursive-schema cases exercise Surface checking only.

<a id="s-library-008"></a>
#### S-LIBRARY-008 - Reading slice lengths and indexed fields

Use `.len` on a host slice to read its length. This works for text slices without reading their elements. On a record, `len` names an ordinary field and requires an exact schema match. A path can index successive slices of host records and end at a word, Bool or slice length.

```vive
Length(order.conditions.len)
order.conditions[position(n)].desc
Length(order.conditions[position(n)].fields.len)
Item(store.rows[position(n)].value)
```

Each record field and indexed element requires its precise public schema. The intermediate handles are read-only and local to the path. A [capture](#s-library-010) can retain a selected record or slice within the function. A text element is available only for [direct equality](#s-library-009). A word or length requires a [determined numeric domain](#s-library-018) and its full interval guard. A Bool leaf retains its type.

A nonliteral index MUST have a determined numeric domain. A Bool index is a type error, and an unresolved parameter is an inference error. A plain unsigned literal, including a parenthesized literal, denotes a position from `0` through `18446744073709551615`. A larger literal gives `S_CONSTANT`. This contextual rule applies to a literal position, including the ordinary Bytes operand case. Compound expressions need a numeric domain. Half-open Bytes windows have their own postfix and admission rules.

For `store.rows[position(n)].value`, evaluation proceeds in this order.

1. Read `store.rows`, then evaluate `position(n)` once and retain the resulting index. If the index expression traps, settle its own temporaries and then the live receiver handles.
2. Perform a checked `get` using that index. On refusal, the destination stays vacant. Clear the live handles and take the modeled Surface trap.
3. On success, read the leaf and clear Bool, record and slice handles in reverse order before checking the terminal numeric domain. Skipping the expression skips every step. Another occurrence starts again from the root.

Core checks the typed `field`, `get`, `len` and `clear` operations. The Rust adapter borrows slices of the original objects, whose backing must remain valid. The [slice tests](../tests/host-fields/slices/README.md) cover static Reference and native cases, reused callback controls and Surface-only literal and loop cases. The handwritten Core comparison includes path accessor code in its cost. The study records the reserved-local correction, the initial import-layout failure and the corrected Root test header.

<a id="s-library-009"></a>
#### S-LIBRARY-009 - Comparing borrowed text

Use `==` or `!=` with two direct host paths ending in text. Either path may traverse several slices of host records and end with an index into a text slice. Every field and element requires its exact public schema. Both leaves MUST be text. The operation produces a Bool and keeps the text borrowed within the expression. This profile excludes a public Text type, string literals, storing or returning the text, aliases, helper arguments, ordered comparisons and mutation.

```vive
pub domain N = 0..63;
pub same(view order:host Order,view index:host Index,i:N,j:N)->Bool {
  return order.conditions[i].fields[0] == index.fields[j].name;
}
```

Equality compares the exact bytes of two valid UTF-8 strings, including empty strings and embedded NULs. It performs no normalization, locale conversion or case folding. Unequal strings produce an ordinary false (`0`). The `!=` operator inverts the Bool while preserving evaluation order and failure behavior.

The checker selects the text or scalar rule from the path types, then validates each written index once without evaluating or rewriting it. At runtime the entire left path is evaluated first. Each receiver is read before its index. The left path and its text stay live during the right read. If a right index traps or a checked `get` fails, clear all live handles from both paths, leave the vacant destination alone and take the enclosing trap. On either comparison result, select the Bool bit, join the branches and clear all handles in reverse order before publishing the Bool. A failed host entry publishes no result.

Surface lowers the comparison to Core `field`, checked `get` and `str-eq` using call-scoped Rust references. Repeating the same path evaluates both occurrences. A provider may return two different strings, each with valid backing. The [text tests](../tests/host-fields/text/README.md) exercise static UTF-8 comparisons and native getter histories, including repeated reads returning different text. The [JSON transport counterexample](../tests/host-fields/text/JSON-TRANSPORT.md) concerns the pinned input tool. Direct UTF-8 tapes preserve the original bytes.

<a id="s-library-010"></a>
#### S-LIBRARY-010 - Capturing a host field

Use `view name := field_path;` to select a borrowed record or slice once at
function entry. In the [field capture example](examples/host-captures.vive),
`rows` retains the slice selected by the first call to the `store.rows`
getter. Reading `rows.len` uses that selection. Reading `store.rows.len`
again calls the getter again, which may select a different slice.

```vive
pub domain Count = 0..63;
pub count(view store:host Store)->Count {
  view rows := store.rows;
  return Count(rows.len);
}
```

Captures MUST form a consecutive group at the start of the function's outer
block. Each initializer MUST start at an explicitly declared incoming
read-only host parameter and follow at least one checked field. The selected
field MUST have an exact host-record or host-slice type, including
`slice.str`. Parentheses may group the path. This declaration takes no type
annotation. A bare name, a call or a computed value cannot supply the
receiver. The usual rules for duplicate names, shadowing and unreachable
statements apply. [S-LIBRARY-011](#s-library-011) permits indexed steps.

A capture has an internal descriptor that records the selected type and the
incoming root's schema. Its only use is as the root of a checked path for a
field, length, index, scalar read or direct text comparison. It cannot be
constructed, copied, rebound, mutated, packed, returned or passed to a
helper. The structured context can show the descriptor, but it has no
public type or signature entry. The host retains the backing data and MUST
keep it valid for the synchronous call. Capturing a record fixes the selected
record. Each subsequent leaf read still invokes the corresponding getter
and must satisfy the applicable UTF-8, domain and bounds checks.

The compiler allocates an initially vacant, typed host slot for each capture
and evaluates initializers once in declaration order. Field selection has no
modeled refusal. After selecting the final handle, the compiler clears the
intermediate handles. A capture's slot needs no numeric initialization, and
cleanup of a path expression MUST retain the slot. Its lifetime spans loop
entry, back edges, `break` and `continue`, including a loop that runs zero
times.

On return, evaluate and check the result before clearing the function's
captures in reverse declaration order. A modeled trap, including one during
result evaluation, clears the live captures in that order before following
the failure continuation. An inlined callee clears its own captures before
resuming its caller. On a trap, callee cleanup precedes caller cleanup.
Shared procedures enforce the same lifetime through checked frames. Clearing
a descriptor ends its local borrow. The incoming root and its backing data
remain live. Native callback unwinding falls outside the modeled cleanup.

The [field capture tests](../tests/host-fields/captures/README.md) compare
lifetimes and getter traces with handwritten Core and stable results with
Surface accessors. Core admission and source maps provide the cleanup
evidence. Grouped field chains and `slice.str` examples have Surface-only
coverage. The original profile excluded mixtures with resources and built-in
`Bytes` or `Words`. [S-MODULE-023](#s-module-023) governs composition in
the current edition.

<a id="s-library-011"></a>
#### S-LIBRARY-011 - Capturing an indexed host record

A leading capture can select a record from a host slice and continue through
more fields or record indices. The final selection MUST be a host record or
slice, including a slice of strings. In the [indexed capture
example](examples/indexed-host-captures.vive), the body can read `row.value`
only after the checked selection of `row` succeeds.

```vive
view row := store.rows[position(n)];
view names := order.conditions[position(n)].fields;
```

The receiver MUST start at an incoming host parameter. An earlier capture
can supply a scalar used in an index, but cannot serve as the receiver of
another capture. A text element cannot be captured. Resolve each schema
step before validating the corresponding index once, using the literal and
domain rules in [S-LIBRARY-008](#s-library-008). At execution, the receiver
getters run first, followed by the index expression, its guards and the
checked element access.

Publish a capture only after its entire initializer succeeds. If initializer
`k` traps while computing the index, checking a guard or fetching an element,
only the first `k−1` captures are live. Clear the current receiver temporaries,
then the earlier captures in reverse declaration order. A refused fetch
leaves its destination vacant, so cleanup MUST skip that slot. The failure
continuation receives no ordinary error payload, and later initializers never
run. On success, subsequent field steps have no modeled refusal. Clear unused
intermediate handles after selecting the final handle. The body and its
callees follow the [function lifetime rules](#s-library-010).

The [indexed capture tests](../tests/host-fields/captures/indexed/README.md)
compare partial initialization traces with handwritten Core and stable values
with accessors. Core admission and maps check which slots are live. Indices
computed from earlier captures and paths ending in a string slice have
Surface checking and emission coverage. In the frozen refusal fixture,
the initializer now succeeds and the subsequent use of a `Row` as a slice
raises `S_TYPE`.

<a id="s-catalog-001"></a>
#### S-CATALOG-001 - Declaring a group of private host getters

When several checked Core getters share a Surface result type, name them in
a private `core {…}->Result;` declaration. Surface derives each receiver from
the selected provider. The author supplies the result contract. A
[public wrapper](examples/projection-group.vive) can call the resulting
private function.

```vive
domain Count = 0..4294967295;
sum CountRead { Err, Ok(Count) }
core {host_order_count,host_index_count}->CountRead;
```

The parser recognizes `core` as a group marker only before `{` in declaration
position. Functions and domains may still be named `core`, and `= core` can
still name an explicit target. The group MUST list at least one bare provider
name. Each member reserves its name across the module, including later
declarations and other groups. The marker itself reserves no name. Qualified
names, aliases, wildcards, generic selection and `pub` groups are unsupported.

Each name MUST resolve to exactly one public, nongeneric procedure in the
currently checked provider. The procedure MUST have two distinct formal
names, in the provider's declared order, with no loan or paired origin.

| Formal | Required type and mode | Live on |
| --- | --- | --- |
| Receiver | Exact host record, `valueInput: true`, with a valid, nonreserved Surface parameter name | Entry, success and refusal |
| Output | Ordinary word in a vacant slot, with no value-input mode | Success only |

[S-LIBRARY-005](#s-library-005) requires a complete public `hostView: true`
schema for the receiver and every reachable host record. The group accepts
no extra inputs or outputs, owners, writable views or procedure families.

Each member expands to a private bodyless function with the exact Core
target, the provider's receiver name and type, explicit `view` access and
the authored result annotation. The result MUST be a closed scalar outcome
with a nullary `Err` and an `Ok` carrying one numeric-domain value or Bool.
The declaration order determines the tags. In the example, the `Count`
annotation requires a range check on the returned word, even if the caller
discards it. A getter's name supplies no bound or purity guarantee. Ordinary
refusal produces `Err`. A failed payload guard takes the Surface trap path.

Parsing records the member names and result syntax. Every check MUST expand
the group against the current provider before host preflight, profile
selection and signature inference. Expand every parsed module before linking,
including unused groups in unreachable imports. An import-free check expands
its groups after parsing. A cached expansion or reconstructed Core source
cannot supply the required current interface. Missing, duplicate or
incompatible metadata MUST cause refusal before publication. The ordinary
declaration, graph and compiler-work rules apply.

Linking resolves nominal identities and preserves the exact private targets.
The structured context identifies each derived signature as a Core binding
at its authored member and group location. It has no editable synthetic
body or separate API fingerprint. Public wrappers use the ordinary API
closure and fingerprint. Provider-bound edit revisions cover the full
Surface graph and ordered provider source snapshot, including private
declarations and comments. The compiler trusts the provider to supply
authentic metadata. Calls still require Core admission and validation of the
selected backend.

The [frozen contract](../tests/projection-catalog/CONTRACT.md) at
`9bdabd7ed6c9713dd8d4bb913df891afc35eacac` records expected results,
admission, malformed metadata and freshness checks. The [paired
replay](../tests/projection-catalog/README.md) at matching Surface and Core
revision `7856338a35da40cf8fd55fe1b848b29c2759f520` checked grouped and
explicit declarations on 13 histories, yielding 52 reference and 104 native
observations. A public-tool replay at Surface `a329020d1` and Core
`e69828444` checked stale edits after a provider comment changed and refusal
of an unreachable imported resource. The [source cost
comparison](../tests/projection-catalog/accounting/README.md) at Surface
`eff5a75c2` and Core `22e66a487` checked 23 histories, including the
original 13, against handwritten Core. It recorded 115 reference and 230
native observations. The complete source counts fell short of the 2×
target. Broader editor behavior, getter traces and whole-agent costs remain
open.

#### Borrowing application records in framed procedures

Declare or import a `host` record with the fields the procedure needs. Put typed groups on the header or on indented lines. In a braced module, write `pub host Group { rows:Row[]; }`. The field types `Row[]`, `slice<Row>` and `slice.Row` select the same borrowed sequence. A field or local capture may use an alias of its type, including an applied alias such as `Items<Row>` for `type Items<T> = T[]`. Here, a group contains rows, and each row has an embedded detail. The helper reads that detail through the incoming borrow.

```vive
host Detail amount:word ready:bool
host Row label:str detail:Detail visits:word
host Group rows:Row[]

fn checked_amount(val detail:Detail) -> amount:word ! amount
  amount = detail.amount
  guard detail.ready
```

In the caller, `row = group.rows[index]` yields a borrowed `Row`. An index outside `group.rows.len` takes the current refusal continuation. `row.label == needle` compares complete byte strings, including embedded zeros. `amount = checked_amount(row.detail)?` passes the borrowed detail to the helper. Both exits publish `amount` because the assignment precedes the guard and the signature includes `amount` on both sides of `!`. The `ready` field selects the exit. [Declarations](../../core/tests/integration/checked_optimizer/member_fields.vive) · [Caller](../../core/tests/integration/checked_optimizer/members.vive)

In a logical procedure, `view row := group.rows[index]` and
`view rows:Row[] := group.rows` each bind one host descriptor. The
optional `view` marker requires a host record or a host slice. A
declaration reads its initializer at that point in the procedure.
If `view` names the first of two destinations, write a comma as in
`view, size := pair()?`. To initialize both names from one typed value,
write `let view x:T = value`.

Binding `rows := group.rows` and then `saved := rows` copies the borrowed
descriptor. Both names refer to the same backing and are subject to the
same callback invalidation. [Copied slice](../../core/tests/integration/checked_optimizer/host_callbacks.vive)

The application supplies C member paths at export time. Each selection uses its receiver's public schema. A provider that might replace the underlying rows invalidates a projected `row` on both exits. Repeating `group.rows[index]` uses the current backing and checks the new length. A binding may promise that a particular provider preserves its mapped storage. In nested selections, evaluate the receiver before its index. If selection fails, release intermediate handles in reverse order and unwind the duties still live after evaluating the index. Captures stay inside the call. [C mappings and lifetimes](../../core/spec/SPEC.md#mapped-c-records) · [Native interface report](../../core/spec/SPEC.md#native-export-metadata) · [Nested selection](../tests/host-fields/slices/two-index.vive)

### Borrow a native allocation

In the module defining a private noncopyable record, declare
`extern region page_bytes(edit page:PageOwner) -> data:mutbytes@page = address extent`.
The final names select distinct `word` fields of the record. Add
`pub` to make the loan available to callers in other modules.
The owner stays live on both exits. Only success produces a view.
Exclusive access to the owner resumes when the last derived loan ends.
To lend editable rows, return `mutview<E>@page` and supply an element
count. The [row type](../../core/design/packages.md#edit-typed-rows-in-place)
must have a plain C representation that accepts all bit patterns.

For shared reads, use `owner:ref<PageOwner>` and return
`rows:slice<E>@owner`. The count is in elements. Choose `u8`
for bytes, `bytes` for a table of byte descriptors, or a plain
C element type. This form allows overlapping reads.

A single address field lends one initialized object as `&T@owner`
from a shared owner. The special targets `layout`, `initialize` and `location`
support [stationary storage](../../core/design/packages.md#keep-one-value-at-a-stable-address).
`layout` takes a shared `&buffer<T>` and returns the native size and
alignment of `T` even for an empty buffer.
`initialize` moves a mobile, disposable value into vacant storage
on success and keeps it live on refusal. `location` returns the
address of a referenced object or the data pointer of a byte view.
With a shared anchor and an explicit address, it lends the object as
`&T@anchor`. The provider guarantees that the anchor covers the
lifetime of the object at that address.

The [native region contract](../../core/spec/SPEC.md#borrowing-a-native-allocation)
requires a separate grant from the host. The owning module guarantees
that the bytes are initialized and stable for every derived loan.
For edits it must guarantee exclusivity, and for shared reads it
must prevent mutation of the storage and any borrowed rows.
See the [allocator example](../../core/tests/integration/allocators/pins.vive).

### C providers and synchronous callbacks

A granted C provider can receive fixed scalars, inline arrays and public C products by value. It writes fresh outputs through staging pointers, and each exit publishes the values its contract declares live. A fresh nominal record of words becomes available with all its fields together on success. A Core foreign leaf with the specific transfer grant can take a whole word buffer on success and retain the input on refusal. The scalar-0 word interface excludes that owner transfer. [Object providers](../../core/tests/integration/object_providers/README.md) · [Record results](../../core/spec/SPEC.md#foreign-word-record-results) · [Core foreign leaves](../../core/spec/SPEC.md#vc-013)

The provider must honor layout, valid representations, writable extents, aliasing, retention and the non-unwinding contract. For a `noescape` provider, an initialized `ref<T>` with a C object representation crosses as a const pointer. A `slice<T>` also supplies the element count. Byte descriptors supply the byte count. Borrowed inputs remain live on both exits. Concurrent calls additionally require `threadsafe`. In a logical declaration, `extern c threadsafe noescape` lets a worker lend initialized bytes for the call. One immutable Core `bytes` input can supply two joined workers or two read parameters of a single worker. Each read has its own logical capture. Writable views and owners require exclusive access. [Worker example](../../core/spec/examples/worker-shared-bytes.vive)

Use `via` on a scoped foreign declaration to bind a checked callback. For example, `extern c noescape walk<C>(edit state:C, data:bytes) -> sum:word = visit_lines via Visitor.line<C>` supplies `state` as the receiver. The receiver is a nominal value or shared reference retained on both exits. The driver must grant the editing authority the callback needs. At the C boundary a typed boolean callback pointer and opaque context pointer replace the receiver. On each invocation the callback receives that same context first. The other arguments follow the scoped ABI. The callback cannot return borrowed slots or transfer owned buffers.

Use `via add_weight(weights, dst)` to bind the named leading parameters to the opaque
context in declaration order. The first parameter may also be a borrowed byte view or
typed slice. Each additional capture is a byte view or typed slice retained on both
ordinary exits. Each invocation sees the same views and any edits to their storage.
The remaining parameters on the driver and callback use the scoped C ABI.
[Weighted line scanner](../../core/tests/integration/foreign_callback/loans.vive)

A scoped driver declared `extern c noescape default_fp` supplies
default floating-point controls for each callback and restores the
caller’s environment on return. The host must honor this declaration.
Only arithmetic reachable outside such a scope requires default
controls from the caller. Each nested callback has its own requirements.
If it needs no deterministic arithmetic, a host call inside it can observe
control changes made by a previous host call there. Use the [standard scope](../../core/std/native-services.md)
when the worker needs deterministic arithmetic inside an ambient host.

Use `extern c noescape saved_fp` for a driver that starts each
callback with the caller's controls and restores them on return.
Accrued exception flags remain visible. A callback with deterministic
arithmetic still requires its caller to supply default controls.

Write `extern c noescape ambient` when the callback must use the rounding
or subnormal mode selected by the provider. The declared callback and its
callees must stay on the current thread, preserve controls and use ambient
arithmetic. Both `noescape ambient` and `threadsafe noescape ambient`
require `via`. The driver receives the ordinary typed callback and its
borrowed context. [Core rule](../../core/spec/SPEC.md#synchronous-callbacks)
and [rounding example](../../core/tests/integration/foreign_callback/rounding.vive)

After the callback context, `edit x:T` receives a writable pointer to a
live scalar, fixed array or ordinary `repr C` product. `edit xs:mutview<T>`
receives a writable pointer to the first element and a `size_t` element
count. The caller must lend initialized, aligned storage exclusively for
each invocation. Both ordinary exits retain the inputs and their edits.
Fresh outputs are published only on their declared exits.
[Mutable callback example](../../core/tests/integration/foreign_callback/edits.c)

A synchronous callback can borrow an open interface as `ref<I>`. Its
methods can lend views tied to that receiver for the duration of the
callback. The host can keep an address-sensitive native object in place
while Vive operates on its views. The callback cannot return a view to
the provider. [Stack-local example](../../core/tests/integration/foreign_callback/README.md#lend-a-native-object-without-moving-it)

An explicitly edited live C object or scalar passed to a direct provider requires `noescape` and a writable pointer in the C signature. Both ordinary exits retain the input and its edits. The provider must return valid values and release its references by the end of the call. `mutbytes` uses the pointer and byte count.

The C provider may call back zero or more times on the calling thread. It must respect exclusive access and end its use of the callback and context before returning. A fault disables further calls on that context and propagates through the driver. The callback contributes method choices, provider grants and worker effects to admission. Execution of the provider is native and trusted. Its callback lifetime is synchronous. [Callback clients](../../core/tests/integration/foreign_callback/README.md)

### Exporting callable entries

Use `emit-core-export` to produce Core source for one entry, or `emit-core-exports` to produce a group. A native consumer selects a C symbol and ABI when it admits the resulting Core. For a packaged native library, see [S-BUILD-004](#s-build-004) and the [build guide](../BUILDING.md).

<a id="s-export-001"></a>
**S-EXPORT-001 - Named callable modules.** For a value function, `--entry` selects the Surface declaration and `--export-name` selects its public Core name. The default Core name is `surface_export`. An explicit name MUST match `[A-Za-z_][A-Za-z_0-9]*` and avoid public procedure names in the supplied provider, including an unused provider. Invalid names or collisions reject before writing the product or its source map. Naming the Core entry preserves the Surface API fingerprint, argument order, results, guards and traps. In `build-lib`, `--export-name` selects the library symbol. [Command options](../../core/Vive/Surface/Driver/Options.lean)

```sh
./surface/vive emit-core-export surface/tests/named-exports/left.vive \
  --entry left --export-name left_entry --calls shared --output /tmp/left.vive
./surface/vive emit-core-export surface/tests/named-exports/right.vive \
  --entry right --export-name right_entry --calls shared --output /tmp/right.vive
```

A Core client can import these files and call `left_entry` and `right_entry`. Explicitly named shared emission keeps each generated helper private. Helper names MUST avoid the selected public name and public procedures of providers imported into the emitted unit. An unused provider reserves no private helper names. If the public name is `surface_fn_1`, the emitter chooses another helper name. Independent modules can reuse private spellings. Core rejects duplicate public entries and external access to private helpers. The unnamed value export uses its default source, map and helper visibility. [Composition cases](../tests/named-exports/README.md)

For a frame module, the default export name is the original procedure name. A different name adds a forwarding tail call with the same frame. The bare name MUST match `[A-Za-z_][A-Za-z_0-9-]*` and avoid all local and imported public procedure names, including generic names. A generic alias inherits the original type parameters and bounds. An explicit parameter list MUST match the original. Bundle symbols follow the same collision rule. Private names in other files remain available. Relocated file imports resolve to their original targets. At native export, `nativeC export FILE NAME C_SYMBOL` selects the Core entry and the C symbol separately. [Frame emission](../../core/Vive/Surface/Driver/Frame.lean)

If a frame depends on a sibling's private grant, a compiler-generated private capture or an interface identity required by a generic implementation or dynamic receiver, the product imports the original file. The selected Core name remains callable. Only the defining file can use its private grants. The map covers instructions in the generated file and can be empty for a single import. [File and interface examples](../tests/component/test_named_exports.py)

<a id="s-export-002"></a>
**S-EXPORT-002 - Callable export groups.** Repeat `--entry NAME` in `emit-core-exports FILE --entry NAME ... --output-dir DIR` to select a nonempty ordered list of distinct public entries. You can name a bundled module, such as `std.words`, in place of `FILE`. A new project override invalidates the selection before publication. The command checks the source graph and writes an indexed Core file and source map for each selection. The manifest records each public API, Core entry, call strategy and the source revision. For value entries, `--calls` accepts `inline`, `shared` and `auto`. Each selected signature must satisfy its host ABI, including the declared access for builtin `Bytes` or `Words`. A nominal domain with either spelling stays scalar. [Group planner](../tools/export_groups.py) · [Value export driver](../../core/Vive/Surface/Driver/Request.lean)

| Input profile | Default entry in each product | Manifest and admission |
| --- | --- | --- |
| Value function | `surface_export` | Top-level `profile` is `scalar-0`, and each `api.profile` names the entry's ABI. `core_admission` is `not-run`. Admit the emitted Core before use. |
| Frame module | Selected procedure name | `profile` is `frame` and `core_admission` is `checked` for the loaded frame graph. Admit the emitted product for its intended host. |

For a value group, the running compiler checks the providers selected by bundled imports. `--core-library FILE` replaces that selection as in [S-BUILD-003](#s-build-003). Before publication, the provider sources and import targets MUST still match the captured graph. The manifest records its `provider_revision` separately from the Surface `revision`. Generated Core imports the original provider files by relative path. Those files remain dependencies when a consumer admits the products.

Add `--bundle` to name the roots `bundle_entry_0`, `bundle_entry_1` and so on in selection order. The bundle adds `exports.vive`, an ordinary module importing the indexed products. Both the manifest and success response name it in the relative `core_module` field. Value products use private helpers under [S-EXPORT-001](#s-export-001). Frame products forward to the imported source procedures. Each forwarding file imports the builtin protocols used by the selected frame and declares its original grants. To build a native library from the module, use Core's `nativeC export-many` with explicit root and symbol pairs. Emission finishes at Core source. [Group corpus](../tests/export-groups/PLAN.md) · [Read-only group cases](../tests/export-groups/views/CONTRACT.md)

**Publishing a group.** The destination MUST be absent, including empty directories and dangling symlinks. Every selection and product MUST validate before reserving the directory. The source bytes and logical import targets MUST still match the checked graph before publication. The command publishes `manifest.json` only after writing all products and completing the final freshness check. A validation failure MUST NOT publish a prefix or overwrite existing contents. An abrupt exit may leave a directory without a manifest. Treat the directory as incomplete and use a fresh destination on retry.

#### Native wrapper and target admission

For an ordinary logical input, the exporter rejects a possible write to a
by-value record or array, including through a helper or before refusal.
Declare `edit p:T` to update the caller’s object or `val p:T` to change
a local copy.

For a public `repr C` record or a fixed array with a C object representation, `p:T` gives the worker a copy, `p:ref<T>` lends the caller’s object for reading and `edit p:T` lends it for writing. The wrapper checks alignment, conflicting ranges and field refinements before the worker starts. After entry the caller sees completed edits on both success and refusal. For example, `mark` copies `other.serial` into `p.serial` before reading `p.values[index]`. If the index is out of bounds, the caller sees the copied serial and the original value at the result pointer. [Packet example](../../core/tests/integration/objects/packets.vive) · [C caller](../../core/tests/integration/objects/client.c) · [C and Rust parameter types](../../core/spec/SPEC.md#native-c-wrapper)

Scalars pass by value. An edited scalar can be exported if the compiler establishes that both ordinary exits preserve its input value. To publish a scalar edit, take a `val` input in a wrapper, edit the local and return the updated value. If the caller needs that value on refusal, handle the refusal in the wrapper and return a status and the value together. [Core result publication](../../core/spec/SPEC.md#result-publication-and-visible-writes)

The native host must preserve each entry's types, backing, outcomes and validity guards. An external batch checks provider signatures and public names before emitting C files. A package can place several workers in one object. Private declarations still require their own grants. The binding contract covers invalid representations, ownership, aliasing, callback reentry, threads, suspension and unwind policy. A wire codec defines transport independently of in-memory layout. Supply explicit layouts for C objects and use the generated bindings for Rust. [Checked packages](../../core/design/packages.md) · [Core host admission](../../core/spec/SPEC.md#vc-013)

To call `ambient_f32_add` from a logical procedure in a package, select
`ambient_f32` from `std`. In the final host manifest, set
`trust = ["std@1/ambient_f32.vive"]` under `[native]`. The addition uses
the caller’s rounding mode and can set sticky flags or trap on an
enabled exception. If the entry also reaches an ordinary `fp.add`,
its wrapper checks for deterministic
floating-point controls before executing either operation. See the
[paired rule and rounding example](../../core/spec/SPEC.md#declaring-ambient-operations).

A status-only Core C export in the default pointer ABI returns `bool` without result pointers and spells an empty parameter list `(void)`. Preflight checks the views, and each exit follows its declared write and refusal rules. Surface scalar exports publish scalar words or a tag and payload. The optional Core C11 struct carrier places its call status alongside the word results. A successful call can carry a Surface `Err`. Check the call status before interpreting the outcome tag. [Core host results](../../core/bench/host-results/README.md)

**Calling a Core assembly leaf.** Use `private asm fn` with ordinary typed inputs and results. A leaf can provide several implementations
of one checked frame. For example, `target x86_64 cpu.avx512f cpu.avx512cd`
requires both features at runtime. The first matching alternative in source
order runs. If none qualifies, the leaf refuses and the caller can take a
portable path. On Linux AArch64, a requirement such as
`__ARM_FEATURE_CRC32.HWCAP_CRC32.crc` admits a baseline build when
the OS advertises the instruction. A build targeting CRC needs no
runtime query. Grant the declaring module's `asm:` origin in `[native].trust`
when building the package. [Core assembly rules](../../core/spec/SPEC.md#native-assembly)

List live word inputs after `operand rm` in a target section to allow
register or memory sources for those words. Their values are captured
before the instruction block and can be read after stores to a borrowed
view. Each named operand's instructions must accept both locations.
Use `operand scratch src src_len` to advance a private pointer and
count inside one instruction block. Select each input individually.
The C compiler gives every selected live word, view address or length
its own initialized early-clobber register. Its final value expires
when the block finishes. The caller keeps the original descriptor
and the block must respect its borrowed bounds. Operand modes are
scoped to the current `target`, with one mode per name.
[Multi-target example](../../core/tests/integration/native_assembly/memory_inputs.vive)

A private instruction leaf can read a `slice<T>` of plain native elements
directly. The leaf gets the original address and element count. A caller
can lend the same slice to its portable fallback. See
[`last_stop`](../../core/tests/integration/native_assembly/segments.vive).

Use `entries:slice<bytes>` for a sequence of read-only byte regions. `block = entries[i]` borrows one region. Its length can be zero. An index outside the sequence refuses. Each byte access checks the selected region’s extent, and its loan retains the input origin. [Segment example](../../core/tests/integration/native_assembly/segments.vive) · [C descriptor requirements](../../core/spec/SPEC.md#vc-013)

An inline export can reach a private assembly leaf under that exact origin grant. Selection uses the header caller’s architecture, feature flags and `VIVE_DISABLE_ASM`. A target-only private leaf with no parameters or results can probe an alternative before a portable fallback. [Header conditions](../../core/spec/SPEC.md#native-export-metadata)

A `local` entry such as `"read.vive#compact"` selects a concrete worker by its package-relative file and procedure name. When reachable from a C export, it has a separate worker unit with the same local import policy. Selecting a worker adds no C entry and leaves the procedure’s visibility unchanged. Callers may still import eligible definitions.

A file and procedure selector in `native.inline` requests early native
inlining wherever a caller already has an eligible local definition.
The request follows indexed edits through eligible workers that select
a resident or adapt its frame for one call. The checks, both exits,
visibility, ABI and separate calls stay unchanged.
The `native.inline_in` table maps a source selector such as
`"lib.vive#twice"` to additional worker names for that entry alone.
A bare name selects a procedure in the same file. A file-qualified
name selects a procedure in the named file. The entry may select itself
to request inlining of the local implementation into its adapter.
[Select a helper](../../core/design/packages.md#inline-a-helper-at-its-vive-call-sites)

For [VC-013](#vc-013), the final package can map a declaring
module’s exact origin to a relative C include name under
`[native.headers]`. The include follows each C unit or inline body
that contains the provider. It appears after the generated types
and before the checked prototypes. The module still needs its
`native.trust` grant. The host supplies the header.

For several files with the same authority and package version, use
the [grouped grant table](../../core/design/packages.md#select-a-native-standard-module).
Under `[native.trust]`, `"asm:wire@1" = "codec crc"` grants only
`asm:wire@1/codec.vive` and `asm:wire@1/crc.vive`. As with `sources`,
use an array for literal paths, including filenames with spaces.

Under `[native]`, `separate = ["arithmetic.vive"]` keeps calls to that file’s shared workers from other generated units on their external ABI, including when `local` is set. Specify a package-relative path from `VIVE_ORIGIN`. Same-file calls may import the body, and an explicit `inline` export embeds eligible bodies in the header up to any linked store worker. The planner selects a compiled worker when a callee takes a store and needs to own or change storage directly. This includes the editor generated for an indexed call. Use `local` to stop expansion earlier.

For an optimized C export, `[native] local` selects host workers that can import eligible callees across packages. For inline exports, `[native] split_headers` puts declarations and code macros in `package-decls.h` and groups inline bodies by declaring source. `package.h` includes the full set. [Core placement and header rules](../../core/spec/SPEC.md#native-export-metadata)

Use `[native] signatures = "packet_api"` to let a dynamic client read the
library's [C function signatures](../../core/design/packages.md#read-function-signatures-from-a-library).
Moving a procedure between Surface and Core preserves its row when its
checked host interface stays the same.

An [inline worker](../../core/design/packages.md) may keep a variant
while it lends or transfers another field. On a fault it cleans up
the active arm of the retained variant.

A status export can retain `slots<T>` and `buffer<T>` owners across
C or C++ calls. Pass an editable handle or a shared `ref` to it.
Both ordinary exits preserve the owners. A fault disables editable
handles until reset. Residents must support disposal and cannot hold
call-scoped loans. A buffer exposes its initialized elements to a
host span only when they have an unrestricted C layout. Other
residents stay opaque. A procedure can lend a public part of a
private record or an active variant payload.
[Handle lifecycle](../../core/spec/SPEC.md#copying-a-buffer-or-keeping-a-slot-store)

A result such as `part:slice<Item>@store` or `head:ref<Item>@store`
lends existing data to the host on success. A retained input reference,
slice or handle can back the loan. The caller must finish using the
result before editing, moving or releasing the backing storage.
[Typed C++ caller](../../core/design/packages.md#grow-a-buffer-and-lend-its-contents)

A fresh result such as `image:Image` can place a private mobile
record with owned stores in a vacant C++ `vv_val_Image`. Read it
through `image:ref<Image>` or retain it through `edit image:Image`.
An open method can lend it as `image:ref<Image>@self`. The caller
must end the loan before changing the owner. An overlapping edit
through a callback is invalid.
[Inline ownership](../../core/design/packages.md#own-a-private-record-in-the-caller)

An export can lend a private field of a retained owner. For example,
[`print_parts`](../../core/tests/integration/packages/queue/image.vive)
returns `whole:ref<Print>@job` and `ticket:ref<Ticket>@job`. Both loans
depend on `job`. For a private owner type `X`, a C++ shared input
accepts an owner lvalue or a read-only `vv_ref_X`. With `v` naming
`vive::borrowed`, `v::get_if<v::vive_print_parts>(saved)` returns
the two readers together as an optional tuple. A host method can
return that same tuple, including refusal. A copy of either reader
cannot edit or transfer the value. Keep `saved` live and at the same
address. End both loans before editing, moving or resetting it.
[C descriptors and callback results](../../core/spec/SPEC.md#vc-013)

To pass a private mobile product, variant or fixed array to a `take`
parameter, end its loans and pass the original C++ `value_owner` with
`std::move`. A failed entry check leaves ownership unchanged. Once the
worker runs, the declared exit decides whether the same carrier keeps
the owner. In [`advance_ticket`](../../core/tests/integration/packages/queue/image.vive),
`! newer` returns the ticket on refusal. Success moves it into
`current`. A worker fault leaves both carriers vacant.

A C++20 host can [pin an owner](../../core/design/packages.md#keep-a-version-alive-across-a-callback)
with `vive::local_shared<T>` when a callback might replace it.
Keep every handle on one thread. Copy a handle to retain read access
through the last use of a loan. An edit requires sole ownership.
For a versioned update, the host may also lend a fresh target and
the pinned original. Surface sees ordinary `edit` and `ref` parameters
and can decide whether to publish a fresh version.

For repeated calls from C++, `call_sites` reuses range checks while you supply storage each time. With `bound_calls`, bind all pointers and counts once. Keep the retained storage and output locations valid. With `slice<bytes>`, keep the table and each descriptor fixed until reset. You can update the payload bytes between calls.

A [watched loan](../../core/design/packages.md#watch-the-arguments-that-can-change)
can provide a different reader on the next call. When writable
storage stays fixed, the binder can reuse its separation checks for
unchanged readers. The handle and its package identity are checked
on each invocation.

Bind a taking input as an lvalue. Each call must supply it again at
the bound address, as in `vive::borrowed::call(advance, std::move(newer), expected)`.
[C++ ticket example](../../core/tests/integration/packages/queue/client.cc)

To supply a fresh loan to a bound worker, list the public name of the flat borrowed input under [`native.reborrow`](../../core/design/packages.md#pass-a-fresh-loan-to-a-bound-worker). Pass it and any by-value inputs in declaration order. The worker checks for the same address and count and uses the pointer from the current call. A matching single-method interface can pass the loan directly. A one-element `slice<T>` or `mutview<T>` can supply one shared or edited object of the same type. The adapter checks the count and the bound address. All adapters run the same checked procedure. [Lifetime requirements](../../core/design/packages.md#bind-stable-storage-once)

Core rejects C11 keywords as foreign symbols and granted destructor symbols. Sparse storage reserves the exact helper names `vv_slots_find` and `vv_slots_mask`. Byte-prefix scans reserve `vv_byte_mismatch` and `vv_byte_word_mismatch`. Banked and copied-owner wrappers also reserve `vive_allocation_policy`. Choose another `vive_` wrapper symbol when migrating a conflicting export. Target admission and declaring-module grants apply independently of the generated Core name. [Core symbol rules](../../core/spec/SPEC.md#vc-013)

**Native arithmetic.** A framed declaration such as `private ambient scale f32.region_expr x0 * from_i32(x1)` permits target arithmetic in a checked loop. The signed input must fit its width. Use `private ambient energy f64.region_expr ordered x0 + x1*x1` for an ordered recurrence, including an accumulator stored in a byte view. The target compiler controls multiply-add contraction and the exception flags raised by a comparison in the data pass. For example, a vectorized less-than on a quiet NaN can set `FE_INVALID` while producing 0. Core checks the loop's access bounds and input widths before entering the native region. If those checks cannot establish the required geometry, execution uses the ordinary checked worker. [Native loop arithmetic](../../core/spec/SPEC.md#native-loop-arithmetic)

Private `lrint` and `llrint` expressions return integers under the native rounding environment and target C widths. Core's native module selection and private typed assembly require authority from the declaring module. These are Core target capabilities. [Target admission](../../core/spec/SPEC.md#vc-013)

### Rust bindings and owned values

The borrowed Rust binding calls the checked native worker and decodes the declared payload on either ordinary exit. It can lend shared or exclusive bytes, word slices, records and strings for the duration of a call. Rust accessors preserve each projection's lifetime. A typed slice and its attached position stay in the worker. A word-facing interface may use internal floating arithmetic subject to Core entry checks. The exposed formals still use their declared host types. [Core host bindings](../../core/spec/SPEC.md#vc-013)

Core's experimental `nativeOwn` packages a checked graph with explicit grants for opaque Rust values inside ordinary owners, resident loans rooted at a receiver and synchronous incoming `&[u8]`. Admission requires compatible target geometry, live objects, valid borrowed payloads and non-unwinding providers. Moving an owner across threads requires a thread-neutral provider assertion and the transitive Rust bounds. A freestanding anchored or paired record depends on a live view that this host cannot represent, even if the record is disposable. The dependency occupies no runtime field. Surface must retain the dependency or reject the connector.

The owning API offers by-value inputs and `Slot<T>` companions with explicit live or vacant states. Invalid entry occupancy performs no C call or transfer. Once the worker starts, either ordinary exit can consume inputs. Recover occupancy from the selected exit. Private storage placement and C access qualifiers depend on analysis of complete inline footprints, distinct outputs, disjoint backing, pointer origins and address-observing providers. This experiment covers the named Core host path. Surface's scalar-0 ABI stays word-based. [Owning host contract](../../core/spec/SPEC.md#experimental-owning-rust-host) · [Component evidence](../../docs/spec/results/core-owning-host.json)

## Traversal and parallel work

<a id="vc-014"></a>
### VC-014 - Structured traversal preserves access and indices

An [ordinary serial composition](../tests/libraries/scoped-byte-traversal/source.vive)
uses a count loop and a private edit helper. Each iteration computes the
original buffer index, checks it against the input extent, and passes a
call-scoped one-byte window plus that index. A bounds refusal before the call
does not run the helper. It leaves earlier writes intact. If the helper writes
and then refuses, that write is visible; when the call returns, the window
closes and the caller can use the parent again. These are ordinary loop, call
and loan rules, not whole-range preflight or rollback.

The [eight-history replay](../tests/libraries/scoped-byte-traversal/QUALIFIED.json)
checks outcomes, retained writes and native canaries. The separate
[debugger receiver](../tests/libraries/scoped-byte-traversal/README.md#observe-callback-entries-and-returns)
observes entry and return events on retained O0 builds; final bytes alone do
not prove how many times the helper ran.

#### Candidate: structured parallel traversal

`parallel for edit item, index in values { ... }` is a candidate, not an
admitted Surface spelling. A connector would have to preserve original
logical indices and exact visitation under the selected Plan's
normal-completion conditions. Each child would get disjoint edit access;
captures would have to meet access and mobility requirements and the parent
could not use conflicting authority while the children run.

A serial threshold or refused spawn must not skip or duplicate completed
work. Allocation, cancellation and host panic retain their separate
boundaries. The [Core Plan API](../../core/spec/SPEC.md#vc-014) is the target,
not a frontend connector. The first proposed selector is tracked in
[#75](https://github.com/vive-code-lang/vive/issues/75).

```vive
module spec.traversal;
import std.slices;
domain Value = 0..1000;

pub zero(edit values: slices.Span[Value]) -> Unit !{spawn, alloc} {
    parallel for edit item, index in values {
        item = 0;
    }
}
```

Each `item` is an exclusive single-element loan, not a copied scalar. The parent regains its full span authority after traversal completion. A callback that retains `item` beyond its admitted lifetime or captures conflicting parent access must be rejected. This is a source contract for the pending Plan connector.

Core separately supports serial packed-byte maps with optional reverse source-element visitation and forward destination writes. Each element retains its declared byte order, and reverse maps require separate disjoint views. This Core form adds no Surface syntax or parallel traversal connector.

Core libraries can name a finite set of byte layouts and generate a concrete map for each selected combination. Surface scalar-0 has no byte-map declaration or automatic lowering for this family. [Core layout-family example](../../core/spec/examples/storage-layout-family.vive)

## Elaboration and admission

<a id="vc-015"></a>
### VC-015 - Surface must justify its translation

The [Lean specification](../../proofs/lean/README.md) shows how to certify a Surface module and prove a property of its selected Core entry. Each theorem identifies the source form it interprets and the assumptions on inputs and providers.

A conforming implementation performs source/lexical validation, name resolution, contract inference, ownership/effect/dependency checking, and lowering into an explicitly selected Core profile. It retains source spans and required evidence. The exact generated graph and host entry then undergo Core admission. A Core acceptance result is not by itself a proof of the meaning of the originating Surface program.

![A small token of intent crosses elaboration and admission before execution](../../assets/spec/lowering.gif)

Each advertised connector needs accepted and rejected source examples, retained generated Core, independent outputs/errors, resource outcomes and a declared proof/native boundary. A source feature with no valid implementation in the chosen target is rejected as unsupported. Hand-authored lowering fixtures are useful acceptance witnesses, not an implemented translator.

## Optimization and observable behavior

<a id="vc-016"></a>
### VC-016 - Profiles preserve semantics

Development, size and speed profiles must agree on values, effects, ordering, failure behavior and terminal duties. A required safety check must succeed for compilation to proceed. If an optional optimization runs out of time or cannot establish its premises, execution uses the original checked operation.

For example, a loop that writes fields in successive records might refuse while processing its third record. The caller can observe the first two records and any completed fields in the third. Before combining stores, Core must establish the necessary byte ranges and dependencies, including the extent of each borrowed window. The transformed program must preserve those visible writes and their order.

Range facts, initialization, storage bounds, aliasing claims and native attributes apply only to the subject their evidence describes. A mutation invalidating a fact removes it from subsequent reasoning. Static ownership and scope evidence may be erased when unobservable. Cleanup discriminators, synchronization and observable protocol state must retain their behavior.

For the premises of individual optimizations, see [Core VC-016](../../core/spec/SPEC.md#vc-016). It covers packed byte maps, equality and copy loops, narrower private storage, bounds checks and native rendering. The [earlier Surface notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/spec/SPEC.md#optimization-and-observable-behavior) retain the specific modeled proofs and their native boundaries.

## Deployment and implementation limits

<a id="vc-017"></a>
### VC-017 - Runtime roots are explicit

A host can build a package's `[exports]` from C sources with
`vive package emit PACKAGE -o DIR`. The [Core export report](../../core/spec/SPEC.md#native-export-metadata)
lists the generated units and required runtime sources. C and C++ callers
include `package.h` and use the same C ABI and provider grants.

To expose a procedure's checked body to a C or C++ compiler, add its
exported C symbol to `inline` under `[native]` in `vive.toml`. For
`scale = "vive_scale"` under `[exports]`, use `inline = ["vive_scale"]`.
Core checks every reachable worker, including its borrows and ambient
grants, before emitting the header. Eligible workers can borrow byte
views and typed references, slices or views of C values. A direct
`vive_scale(x, &out)` call uses the header body. Taking `&vive_scale`
uses the library symbol. To pass the local header function to a callback,
use `VIVE_INLINE_FN(vive_scale)`.
[Eligible workers and caller requirements](../../core/spec/SPEC.md#native-export-metadata)

For a C++17 host, `vive::entry<Function>` is a typed pointer to
the locally visible header entry or, if there is none, the external
function. Include the desired bodies before instantiating the selector.
C++20 span and handle adapters also have a single address. A handle
parameter accepts an lvalue of the required type and permissions.
It forwards the original descriptor without moving or copying it.
[Passing exports to C++ templates](../../core/design/packages.md#pass-an-export-to-a-c-template)

C++ buffer owners expose `empty()`. A typed buffer lvalue also lends
a reference through `buffer[i]` under the same rules as `buffer.span()[i]`.
[Buffer example](../../core/design/packages.md#grow-a-buffer-and-lend-its-contents)

An inline entry can forward a `slots<T>` or `buffer<T>` argument
or a shared reference to either.
Keep the store live on both ordinary exits. In the
[queue example](../../core/tests/integration/packages/queue/lib.vive),
the entry can test `mode` and call `queue_length(edit state)?`.
Both editable and shared handles permit length, capacity and occupancy
queries. A shared reference also permits checked element borrows and
read-only windows. For example, `queue_capacity` reads the capacity
of a deque inside the queue. The private record can hold buffers and
slot stores. The header only needs a resident's type when the code
uses the resident itself.
The [image example](../../core/tests/integration/packages/queue/image.vive)
returns a slice anchored to the shared store. The caller must keep the
store alive and unchanged while the slice is in use. In `paint_pixel`,
an editable owner lends a mutable window into its buffer field for the
duration of a call. To resize the buffer, forward it to a compiled worker.
Select the worker with `local = ["lib.vive#queue_length"]` under
`[native]` and link the matching library. The worker must be callable
without saved banks. Even when `mode` is zero, the entry performs
the [ordinary handle checks](#vc-013). Refusal preserves prior edits.
A fault disposes the editable stores and disables their handles.
[Forward a store from an inline entry](../../core/design/packages.md#forward-a-store-from-an-inline-entry)

**Native projects.** A root `vive.toml` can select programs in `[bin]` and tests in `[test]`. Each entry takes no inputs. Success with no result exits zero. A single result word supplies an exit code from 0 to 255. Refusal and larger values exit 1. The host supplies arguments as bytes. A `std` dependency selects installed modules. Foreign authority still comes from the final host. [Project commands](../../core/design/packages.md) · [Formatting and serialization](../../core/std/serialization.md)

The [OS library](../../core/std/os.md) uses mobile resources for files, TCP streams and child processes. Close consumes a stream on either exit. Wait consumes a child. Refusal outputs carry platform errno. Full transfers can fail after a visible prefix. The provider and OS implement the system calls. The scheduler certificate supplies no guarantee of disk durability or network completion.

Pure kernels require no scheduler, dynamic type registry, garbage collector or networking runtime merely to use Surface syntax. Features with genuine runtime work declare their dependencies and costs. Deployment accounting includes required libraries, metadata, host runtimes and sidecars. A source-level token saving does not establish smaller or faster native artifacts.

Each target advertises supported numeric families, layouts, foreign capabilities and resource/async features. A Wasm numeric control does not imply Wasm support for all Core profiles. Unsupported target features are diagnosed before native emission. Implementation limits are documented, deterministic and distinct from language arithmetic semantics.

#### Build an executable with fixed inputs

<a id="s-build-001"></a>
**S-BUILD-001 - Size optimization for standalone builds.** `./surface/vive build` binds scalar inputs at build time. A framed scalar entry has raw word slots and one initially vacant result. Bind the resolved live inputs in declaration order. The result can occur anywhere and may get its type from an exit. The generated `main` preserves its protocol grants and whether its result is live on each exit. The resulting executable emits Core observation JSON with raw word payloads. Use [`run`](#s-tool-001) for Surface JSON or [`build-lib`](#s-build-002) for arguments supplied at each call.

With no inputs to bind, `build` and `emit-core` can use an executable
`main` with protocol grants, several result slots or none. A direct build reports profile
`frame` and preserves the status, rows and protocol receipts of that entry.
The build profile for a generated scalar caller is `scalar-0`.
[Build a service](../BUILDING.md#build-a-service-with-no-inputs)

`--opt s` selects `-Os` and removes unused sections at link time. Linux uses separate function and data sections with `--gc-sections`. macOS uses `-dead_strip`. The other optimization levels are `0` and `2` (default). All strategies MUST preserve the observation protocol and program outcomes. Unsupported flags must fail without silently switching strategies. The driver compiles and links to a temporary file beside the destination, sets executable permissions and renames it into place. A compiler or linker failure preserves any existing target's bytes and permissions. [Native build driver](../../core/Vive/Surface/Driver/Native.lean) · [Size and publication cases](../tests/build/size/README.md)

#### Package callable entries for Linux

<a id="s-build-002"></a>
**S-BUILD-002 - Single entry.** `./surface/vive build-lib FILE --entry NAME --output DIR` builds a shared library with a closed public entry. The source can be a standard module name such as `std.search`. The builder checks for local overrides again before publishing the manifest. The default entry is `main`. Supply arguments at runtime through the generated C header. The builder rejects nonempty `--inputs` and `--map`. It checks the source graph, selects an entry admitted by its export ABI, checks the generated Core module and calls `nativeC export-many --value-root`. The selected ABI governs scalar, Bool, copyable outcome, readonly `Bytes` and `Words` inputs, and [record transport](#s-record-006). The generated C MUST compile against the generated header, and unresolved required providers MUST fail at link time. Native rendering, the C compiler and the platform ABI are trusted.

The C symbol defaults to `vive_entry`. Use `--export-name` to choose an ASCII C identifier beginning with `vive_`. Callers MUST inspect the result's `ok` flag before reading payload words. A true flag means the function returned normally, including an ordinary tagged `Err`. A false flag indicates a trap. [Independent C consumers](../tests/build/library/CONTRACT.md)

The bundle contains `libvive.so`, `<symbol>.h`, `api.json`, the Vive license and notice, and `manifest.json`. The manifest records the source revision, public API fingerprint, symbol, call strategy, optimization and byte identity of each distributed member. Specify a new directory with an existing parent. Any existing destination, including an empty directory or symlink, must be rejected intact. The builder rechecks source freshness and publishes the manifest last with no replacement. Readers MUST treat a directory without its manifest as incomplete. On a failed build or stale input the producer removes only files it created. The completion marker provides no guarantee of crash durability or exclusion of concurrent writers. [Bundle publication](../tools/native_library.py)

<a id="s-build-004"></a>
**S-BUILD-004 - Multiple entries.** Use `build-lib FILE --entries NAME... --output DIR` for one or more distinct public entries in selection order. Omit `--entry` and `--export-name`. Each entry must be an ASCII identifier, and generated header names must be distinct ignoring case. The complete graph, including unused declarations, must pass admission. Each selected entry must be visible and satisfy the requested ABI. Core checks the module importing all generated roots before C compilation.

The group contains one `libvive.so`. Each entry has its own `vive_<entry>` symbol, header, API and fingerprint. The umbrella header `vive.h` includes those generated headers. The ordered manifest has status `built-native-library-group` and inventories the distributed files, including the license and notice. The single-entry rules for payloads, freshness and publication apply to the whole group. Both modes accept `--opt 0|2|s`, [call planning](#s-build-006) and [compact layout](#s-build-008). [Group builder](../tools/native_library_group.py) · [Entry validation](../tools/export_groups.py) · [Group cases](../tests/build/library-group/CONTRACT.md)

#### Build with a checked Core provider

<a id="s-build-003"></a>
**S-BUILD-003 - Capture and stage the providers.** `build-lib` selects the Core providers of [bundled value modules](../std/README.md#choose-a-module-and-provider) in module traversal order. A project copy of a value module does not select a provider. `--core-library FILE` replaces the whole selection with that file. The running Surface compiler checks the selected providers by default. `--core-query interpreted` and `--core-query compiled` select a separate declaration query. `--lake PATH` or `LAKE` selects the external toolchain and defaults to interpreted mode.

The provider profile covers ordinary word calls, scalar results and named outcomes, and retained readonly byte or word views. Each binding, including an unused declaration, must satisfy the provider contract. The selected entry must also satisfy the native value ABI. Ownership transfer, mutable or host carriers, stored Core variants, private operation units and native records require separate admission. Provider selection grants no foreign or assembly authority. For source emission, see [S-EXPORT-002](#s-export-002).

1. Capture the providers’ [joint checked interface and source files](../../core/spec/SPEC.md#declaration-queries). Recreate the relative file tree privately, preserving module namespaces, lexical scopes and private grants. If a provider imports bundled libraries, preserve their installation layout so staged checking and native emission resolve to the captured copies. Reject absolute imports, symlinks and unsupported relocations.
2. Reload the staged providers through Core. Their roots, files and redirected imports must match the captured mapping in membership, order and content. Stage the complete Surface graph under its logical import filenames. If a relative import names a file in the provider closure, preserve its relative path and use the same staged file. Recheck the original and staged graphs with their respective providers. Their public APIs and admitted call plans must agree.
3. Use staged inputs throughout Core checking, export and C compilation. This prevents a temporary edit to an original file from affecting generated code even if the edit is reverted before publication.
4. Before publishing the manifest, check freshness of both source trees and both provider trees. A stale input prevents completion. Record the provider revision and the scope of the captured files. [Provider controls](../tests/build/library-provider/CONTRACT.md)

<a id="s-build-005"></a>
**S-BUILD-005 - Shared providers for a group.** With `--entries`, stage one provider graph and one Surface graph for the entire selection. Reject empty selections, duplicate or invalid identifiers, case collisions and conflicting flags before querying the providers. Compare every staged `(entry, canonical API)` pair with its original in selection order and compare all binding plans. Every entry uses the staged files. Changes to import resolution, including a new project override for a bundled module, invalidate the build before manifest publication. The group manifest includes provider provenance. [Bundled providers and C caller](../tests/build/library-provider-group/README.md#build-with-bundled-providers) · [Explicit provider cases](../tests/build/library-provider-group/CONTRACT.md) · [Earlier refusal and adoption](../tests/build/library-provider-group/ADOPTION.json)

#### Choose how calls are lowered

<a id="s-build-006"></a>
<a id="s-build-007"></a>
**S-BUILD-006 through S-BUILD-007 - Call planning.** With `--calls shared`, the compiler emits shared procedures. The default `inline` strategy switches to sharing for reachable recursion or large expansions. In a large acyclic graph, `auto` can also inline eligible single-use leaves. All strategies preserve argument evaluation order, ordinary refusal, ownership duties, result staging and authored call locations.

The planner counts one expansion for the procedure itself plus the expansions at each call site, saturating at 129. More than 128 expansions, 256 logical slots or 8,192 body lines selects sharing. These thresholds govern the choice of strategy. Automatic planning and inline fallback report the selected strategy and its reason. [Planner](../../core/Vive/Surface/CallPlan.lean) · [Planning cases](../tests/component/test_call_planning.py) · [Earlier rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-build-006)

#### Choose the ELF layout

<a id="s-build-008"></a>
**S-BUILD-008 - Compact Linux libraries.** For either `build-lib` mode, `--link-layout compact` adds `--strip-all` and `-z noseparate-code` independently of optimization and call strategy. The linker receives `--fatal-warnings` so a diagnostic about an ignored option fails the build. Unsupported options must fail before publication. An explicit layout adds `link_layout` to the manifest with its name, transformation flags and diagnostic flags. Omitting the option selects the default flags and manifest schema. Other commands reject this option.

Stripping removes ordinary symbol and debug information while retaining the dynamic exports used by callers. Readonly data may share executable pages. The layout MUST preserve stack and RELRO policy and exclude writable executable segments. Public APIs, fingerprints and generated headers use the ordinary bundle contract. For size comparisons, count all delivered files, including the layout metadata. [Paired layout controls](../tests/build/compact-layout/CONTRACT.md) · [Recorded bundle sizes and limits](../tests/build/compact-layout/QUALIFIED.json)

## Diagnostics and tooling

<a id="vc-018"></a>
### VC-018 - Errors retain the source cause

In an editor diagnostic, a file name can contain colons, spaces or digits. The server uses the longest known path with a valid source address after it and publishes a diagnostic for an open file against its current text and version. [Document choice](../../proofs/lean/ViveProofs/Diagnostics/Editor/Choice.lean)

Native [debug information](../../core/design/debugging.md) maps selected instructions to their authored file and line through specialization. `--debug` retains worker frames except for explicit tail transfers. `--debug-info` permits inlining. Combined instructions can share a source site, eliminated instructions may have no address, and columns and variable types can refer to generated C. Public export names and ABI remain unchanged.

The [language server](../../editors/vive/README.md) resolves visible symbols through checked declarations. With `--project DIR` it uses the package's modules, features, selected implementations and archived contracts. Unsaved editor contents take precedence over disk. A versioned edit proposal does not write the file or buffer. An archive can supply a signature without a navigable definition.

Diagnostics identify an originating source span, rule/contract ID, relevant prior declaration/transition and a stable error category. Generated Core errors are mapped back to the Surface operation and preserved as diagnostic detail. A suggestion is not an automatic semantic change. Structured edits must preserve comments, names, visibility and the canonical source meaning.

A Reference fault reports the recorded file and line and the procedure’s source name. Import qualification and generic specialization retain the lexical name for this message. The issuing frame also identifies the selected worker symbol. [Source of the name](../../proofs/lean/ViveProofs/Diagnostics/Specialization/Restored.lean)

Adapter selection for an exclusive slice or resident edit reports a missing procedure at the requesting instruction or binding. A signature diagnostic uses the declaration site, and a rejected operation uses its own site. [Selection diagnostics](../../proofs/lean/ViveProofs/Diagnostics/SliceIssues/Origin.lean)

The CLI must distinguish syntax, type and admission errors, unsupported capabilities, Reference limits, runtime outcomes and host failures. Use `./surface/vive` for standalone Surface modules and `./vive` for project directories. The [build guide](../BUILDING.md) lists the commands for each source form.

Use `surface/vive signature FILE` to list visible calls, or add
`--entry NAME` to inspect one. A scalar module query uses its checked
module. A value signature spells each nominal type with its local name
or the shortest visible import qualifier. If neither is available, it
keeps the qualified identity. The value API and structured context
keep qualified nominal identities. A framed query resolves the
declaration headers and reports both
logical results and the physical frame. If the file can name ordinary
families or fragments, `templates` lists them in name order. Each row
reports the declaration site, ordered parameters, text defaults, capture
types, whether an indented body is required, and an `instantiate` or
`expand` call. A published input group has kind `signature`, a
header splice and the parameter types, loan paths, modes, literal
defaults and field openings from its declaration. Actual arguments are checked at expansion. Local names
shadow imports. Ambiguous re-exports have no template row. A visible
procedure and template of the same name can both appear under `--entry`,
in `signatures` and `templates` respectively. For a private imported name,
the diagnostic can identify the declaring file and its visibility. A
mode mismatch identifies the formal and the required argument form.
[Signature query](../README.md)

#### Integer inputs and results in JSON

<a id="s-tool-001"></a>
**S-TOOL-001 - Exact integers in Surface tools.** Surface encodes an integer according to its mathematical value so a JSON consumer using binary64 can recover every bit. Use the same encoding in the `--inputs` array and when reading a `run` result.

When a file mixes value functions and framed procedures, a public value function selected by `--entry` keeps its declared input and result types. Its typed `run` reports `value` on success and `status: "trap"` on refusal. Scalar `build` and `emit-core` bind the same typed inputs. A positional Core call or a selected framed procedure retains its physical exits.

For an `f32` or `f64` procedure input, supply a decimal or `bits:WORD`.
In a JSON array, use a string for an exact bit pattern or negative zero.
The procedure reports floating results as unsigned integer bit patterns.
To read all 64 bits, use a JSON reader that preserves large integers.
[Core host contract](../../core/spec/SPEC.md#vc-013)

The following encoding applies to Surface value functions.

| Value | JSON representation | Example |
| --- | --- | --- |
| Integer from −(2⁵³−1) through 2⁵³−1, inclusive | Number | `9007199254740991` |
| Integer outside that interval | Decimal string with an optional minus sign and no leading zeros, plus sign, decimal point or exponent | `"9007199254740992"` |
| Bool | Boolean | `true` |

The CLI decodes integer arguments before checking their declared domains. A domain with a negative lower bound uses a signed 64-bit carrier. Other domains use an unsigned 64-bit carrier. A bare unsafe number, a quoted small integer, a fractional number, a malformed decimal string or an integer outside the carrier is an input error (`S_INPUT`, exit status 2). Bool requires a JSON boolean. A well-encoded input can still fail the entry's domain check.

Surface applies this encoding to public API data before fingerprinting, Core query reports, editor and context metadata, CLI results and integer fields in source maps. Existing safe integer encodings and their fingerprints are stable. Text and null retain their JSON types. The checker uses exact integers internally. The C and Rust ABI and [standalone observation executables](#s-build-001) carry raw Core words. `run` decodes the word using the declared result type before formatting the JSON value. For example, the unsigned word 2⁶⁴−1 represents −1 in a [signed result](#s-numeric-005). [Wire implementation](../../core/Vive/Surface/Driver/Wire.lean) · [Full-word and JavaScript cases](../tests/numeric/full-word/README.md)

For a scalar signature, the [binding theorem](../../proofs/lean/ViveProofs/Wire/Arguments.lean) characterizes exactly which decoded JSON arrays the driver accepts. The [rejection theorem](../../proofs/lean/ViveProofs/Wire/Diagnostics.lean) places every invalid input at the declaration site with code `S_INPUT`. When a successful observation carries the word of a parameter of the same type, the [result theorem](../../proofs/lean/ViveProofs/Wire.lean) recovers the original JSON value.

#### Inspect a package's public callables

<a id="s-tool-002"></a>
**S-TOOL-002 - Checked package signatures.** From the repository root, run `./vive package signature ROOT [--entry NAME]` on a source package directory or its root `.vpkg` archive. The report describes public logical Surface functions, required numeric schemes and public procedures with an admitted frame in that package. If `[package].sources` and the module `packet` both publish `valid`, the report lists both. Use `--entry valid` for the top-level procedure and `--entry packet.valid` for the module member. The query MUST admit the package and decode every logical module before selecting entries. Each map key must match its module's canonical origin. Missing or malformed [required definitions](#s-infer-005) invalidate even a query for a different member. Dependency and cache checks apply to both forms of input.

`templates` describes the root package's published declarations in the same
form as the file query. Use an unqualified template name to select it. This
lookup uses the stored declaration and its original source location.
[Template lookup](../../core/design/packages.md#publish-source-templates)

Rows in `signatures` are sorted by qualified callable name. Each row gives the declaration origin, type binders, parameter names, types and access modes, result lists, and example import and call expressions. Interpret type names in the declaring module. For a value function with a stored implementation header, `declaration` locates the implementation in source and archive queries. A serialized member can have zero for an unknown line or column. Embedded definitions retain their source locations. The archive retains required bodies for checking. The report omits those bodies, native symbols and private finalizers.

A nonempty checked effect bound appears as `effects`. A package row reports the admitted contract, including a declared spawn bound even if its implementation never spawns. A monomorphic source query includes the checked requirements of private callees. An empty bound, including that of a pure numeric template, omits `effects` in the compact report. The canonical API distinguishes an absent annotation from an explicitly empty one. Callers must satisfy S-EFFECT-001.

| Selection | Result |
| --- | --- |
| Private member or finalizer, even if malformed metadata marks the finalizer public | `S_VISIBILITY` |
| Unknown name or missing module qualifier | `S_SIGNATURE` |
| Public Core procedure with its checked header | A frame row with the original location, entry, exits and example calls |
| Physical export in a logical-only projection without its checked header | `S_UNSUPPORTED` |

[Package query](../../core/Vive/Compiler/Package/Signature.lean) · [Logical projection](../../core/Vive/Surface/Package/Signature.lean) · [Design](../tests/queries/package-signatures/DESIGN.md) · [Expected reports](../tests/queries/package-signatures/EXPECTED.json) · [Effect cases](../tests/queries/package-signatures/EFFECTS.md) · [Recorded checks](../tests/queries/package-signatures/QUALIFIED.md)

The [logical query theorem](../../proofs/lean/ViveProofs/Signatures.lean) identifies each public row selected from the logical map, its original module and its compact fields. The command also adds admitted physical procedures and implementation locations. Those steps are outside this theorem. The [required-definition proof](../../proofs/lean/ViveProofs/Signatures/DecodeRequired.lean) follows each embedded body through the ordinary parser and numeric checker before selection. For two admitted logical maps with unique names, [visible agreement](../../proofs/lean/ViveProofs/Signatures/Agreement.lean) transfers a successful reply when the requested public metadata and visibility agree.

## Compilation budgets and agent cost

<a id="vc-019"></a>
### VC-019 - Checking is bounded and reproducible

Source checking is independent of cache hits and worker scheduling. Sharing decisions limit expansion during planning. They impose no source-size, import-depth or frame-width refusal. Host resources, Reference execution fuel and optional optimizer budgets remain finite.

The research target is to solve equivalent tasks with at most half the tokens of idiomatic handwritten Core while preserving the same guarantees. Measure both the complete authored source and all agent work, including setup, tool feedback, repairs and failed attempts. The [study protocol and development results](../TOKENS.md) define matched-source ratios, paired agent-work ratios and cost per accepted task. The held-out comparison for production syntax selection remains open.

## Compatibility and editions

<a id="vc-020"></a>
### VC-020 - Both layers evolve under one contract

For changes to draft 490 programs and checkout commands, see the [source migration guide](../../docs/migration.md). Follow the [CPU compatibility policy](../../docs/spec/CPU.md) for source upgrades, native headers, archives and persistent data. Source edition, build target and native ABI are separate compatibility choices.

This specification, its Core companion and the shared compatibility manifest form one reviewed edition. A change to meaning, outcomes, access, custody, ABI, admission or supported lowering updates both sides in the same logical change. A change affecting one side only records why the companion contract remains compatible. No implementation may claim an unavailable connector on the strength of matching document versions.

Stable rule IDs are retained or explicitly superseded. Breaking changes require an edition/contract revision, migration notes and updated positive/rejection fixtures. Generated HTML is rebuilt from Markdown; it is not edited independently. Relevant Core interface source changes require review of the source lock. See the [maintenance commands and change policy](../../docs/spec/README.md).

<!-- compatibility:start -->
| Contract | Surface | Core target / current boundary | Connector |
| --- | --- | --- | --- |
| [VC-001](../../core/spec/SPEC.md#vc-001) - Meaning and representation | Integers, domains, floats and packed lanes | Typed scalar operations preserve signedness, bounds and the selected overflow policy. | checked procedures |
| [VC-002](../../core/spec/SPEC.md#vc-002) - Evaluation and control | Branches, loops and recursive calls | Each edge must satisfy its destination frame. Recursion need not terminate. | checked procedures |
| [VC-003](../../core/spec/SPEC.md#vc-003) - Every outcome has a contract | Named and anonymous results, products, alternatives and refusal | Calls and matches track the type and live places on each exit. | checked procedures |
| [VC-004](../../core/spec/SPEC.md#vc-004) - Custody survives every path | Explicit transfers and marked cleanup | Mandatory duties must be returned, transferred or settled on every path. | checked procedures |
| [VC-005](../../core/spec/SPEC.md#vc-005) - Loans refer to actual backing | Projected places, anchored records and variants, and single-use destinations | Borrowing follows the actual storage. Mutable access requires separation. | checked procedures |
| [VC-006](../../core/spec/SPEC.md#vc-006) - Liveness is not validity | Typed places and host projections | Live storage can still hold an invalidated host view. Host preservation promises are trusted. | checked procedures |
| [VC-007](../../core/spec/SPEC.md#vc-007) - Values compose their duties | Generic records, variants, arrays and containers | Fields determine storage, copying, disposal and mobility permissions. An initialized cell owns its resident. Sparse field exchange preserves occupancy. | checked procedures |
| [VC-008](../../core/spec/SPEC.md#vc-008) - Scopes own child work | Joined workers, linear task results, resource policies and opt-in progress | Workers split custody, retain shared loans and rejoin. Restricted calls bound effects. Opt-in wait analysis checks modeled lock and channel progress. | checked procedures |
| [VC-009](../../core/spec/SPEC.md#vc-009) - Cancellation is a protocol | Cooperative cancellation and shared owners | A request does not imply completion. The C11 and pthread provider is trusted. | selected native adapters |
| [VC-010](../../core/spec/SPEC.md#vc-010) - Protocol safety and progress are distinct | Channels and synchronization | Ownership and endpoint protocols do not guarantee scheduling progress or freedom from deadlock. | checked procedures |
| [VC-011](../../core/spec/SPEC.md#vc-011) - Libraries declare the protocol once | Provider and resource contracts | Nominal operations belong to their declaring module. Protocol grants remain explicit. | checked procedures |
| [VC-012](../../core/spec/SPEC.md#vc-012) - Public contracts are closed | Modules, interfaces, closures and checked export promises | Specialization checks the selected implementation. Dynamic dispatch selects a closed alternative or calls through a trusted borrowed table. | checked procedures |
| [VC-013](../../core/spec/SPEC.md#vc-013) - The selected host path must admit the values | Native values, layouts and borrowed views | Each selected ABI admits its own layouts, exits and grants. Foreign code and native compilers remain trusted. | selected native adapters |
| [VC-014](../../core/spec/SPEC.md#vc-014) - Structured traversal preserves access and indices | Ordinary serial byte loops and call-scoped windows; structured parallel syntax is a candidate. | The formal traversal Plan remains a separate API. Ordinary loops do not inherit its theorem. | ordinary serial lowering; public Plan connector pending |
| [VC-015](../../core/spec/SPEC.md#vc-015) - Surface must justify its translation | Source mapping and Core admission | A lowered procedure undergoes Core checking. Native agreement is tested for specific inputs. | checked procedures |
| [VC-016](../../core/spec/SPEC.md#vc-016) - Profiles preserve semantics | Call planning and native optimization | Optimizations must preserve the checked behavior. The scheduler certificate covers only its modeled projection. | checked procedures |
| [VC-017](../../core/spec/SPEC.md#vc-017) - Runtime roots are explicit | Libraries, programs and tests | The final host selects exports, providers and runtime dependencies. | selected native adapters |
| [VC-018](../../core/spec/SPEC.md#vc-018) - Errors retain the source cause | Checked queries, editor and debug information | An authored location can correspond to several optimized instructions or none. | selected native adapters |
| [VC-019](../../core/spec/SPEC.md#vc-019) - Checking is bounded and reproducible | Specialization and incremental builds | Sharing thresholds guide code generation. Host resources and Reference fuel remain finite. | checked procedures |
| [VC-020](../../core/spec/SPEC.md#vc-020) - Both layers evolve under one contract | Paired editions and release review | Stable rule IDs, source review and conformance evidence have separate roles. | review process |

### CPU conformance

The [release checks](../../docs/spec/CPU.md#release-checks) run these clients. The report for a particular target records the observed outcomes.

| Executable client | Shared contracts |
| --- | --- |
| [value-composition](../tests/component/test_composable_modules.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-011](#vc-011), [VC-012](#vc-012), [VC-015](#vc-015) |
| [mixed-packages](../../core/tests/integration/packages/mixed_check.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-003](#vc-003), [VC-012](#vc-012), [VC-013](#vc-013), [VC-015](#vc-015), [VC-017](#vc-017) |
| [private-duty-units](../tests/component/test_operation_units.py) | [VC-004](#vc-004), [VC-005](#vc-005), [VC-011](#vc-011), [VC-012](#vc-012) |
| [owned-records](../tests/component/test_owned_records.py) | [VC-003](#vc-003), [VC-004](#vc-004), [VC-007](#vc-007), [VC-012](#vc-012) |
| [private-recursive-inputs](../tests/component/test_private_call_graph.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-012](#vc-012), [VC-015](#vc-015) |
| [allocators](../../core/tests/integration/allocators/check.py) | [VC-004](#vc-004), [VC-007](#vc-007), [VC-013](#vc-013) |
| [integers](../../core/tests/integration/integers/check.py) | [VC-001](#vc-001), [VC-003](#vc-003), [VC-013](#vc-013) |
| [objects](../../core/tests/integration/objects/check.py) | [VC-001](#vc-001), [VC-005](#vc-005), [VC-007](#vc-007), [VC-013](#vc-013) |
| [object-views](../../core/tests/integration/object_views/check.py) | [VC-001](#vc-001), [VC-005](#vc-005), [VC-006](#vc-006), [VC-007](#vc-007), [VC-013](#vc-013) |
| [foreign-callbacks](../../core/tests/integration/foreign_callback/check.py) | [VC-004](#vc-004), [VC-005](#vc-005), [VC-007](#vc-007), [VC-012](#vc-012), [VC-013](#vc-013) |
| [differential](../../core/tests/integration/differential/check.py) | [VC-001](#vc-001), [VC-013](#vc-013), [VC-015](#vc-015), [VC-016](#vc-016) |
| [object-providers](../../core/tests/integration/object_providers/check.py) | [VC-005](#vc-005), [VC-006](#vc-006), [VC-007](#vc-007), [VC-013](#vc-013) |
| [bfloat16](../../core/tests/integration/bfloat16/check.py) | [VC-001](#vc-001) |
| [packed-words](../../core/tests/integration/typed_lanes/check.py) | [VC-001](#vc-001), [VC-015](#vc-015), [VC-016](#vc-016) |
| [octet-loans](../../core/std/tests/byte_buffer/check.py) | [VC-004](#vc-004), [VC-005](#vc-005), [VC-006](#vc-006) |
| [typed-modules](../../core/tests/integration/typed_modules/check.py) | [VC-001](#vc-001), [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-007](#vc-007), [VC-012](#vc-012) |
| [typed-packages](../../core/tests/integration/typed_modules/packages.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-012](#vc-012), [VC-015](#vc-015) |
| [open-interfaces](../../core/tests/integration/open_interface/check.py) | [VC-005](#vc-005), [VC-012](#vc-012), [VC-013](#vc-013) |
| [callables](../../core/tests/integration/callable/check.py) | [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-008](#vc-008), [VC-012](#vc-012) |
| [callable-packages](../../core/tests/integration/callable/packages.py) | [VC-012](#vc-012), [VC-013](#vc-013) |
| [synchronization](../../core/std/tests/sync/check.py) | [VC-004](#vc-004), [VC-008](#vc-008), [VC-009](#vc-009), [VC-010](#vc-010), [VC-011](#vc-011) |
| [native-projects](../../core/tests/integration/packages/check.py) | [VC-012](#vc-012), [VC-013](#vc-013), [VC-015](#vc-015), [VC-016](#vc-016), [VC-017](#vc-017), [VC-019](#vc-019) |
| [editor](../../core/tests/integration/tooling/project_lsp.py) | [VC-012](#vc-012), [VC-018](#vc-018), [VC-019](#vc-019) |
| [native-debug](../../core/tests/integration/tooling/package_debug.py) | [VC-013](#vc-013), [VC-016](#vc-016), [VC-018](#vc-018) |
| [resident-helpers](../tests/component/test_anchored_iterator_gates.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-007](#vc-007), [VC-012](#vc-012) |
| [scoped-groups](../tests/component/test_scoped_tasks.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-008](#vc-008), [VC-009](#vc-009) |
| [edit-groups](../../core/tests/integration/tooling/edits.py) | [VC-001](#vc-001), [VC-003](#vc-003), [VC-012](#vc-012) |
| [proof-coverage](../../core/tests/integration/tooling/inspection.py) | [VC-004](#vc-004), [VC-005](#vc-005), [VC-008](#vc-008), [VC-012](#vc-012) |
| [package-interop](../../core/tests/integration/packages/mixed_oracle.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-012](#vc-012) |
| [durable-receipts](../tests/component/test_durable_kv.py) | [VC-005](#vc-005), [VC-008](#vc-008), [VC-012](#vc-012), [VC-013](#vc-013) |
| [export-promises](../../core/tests/integration/packages/scoped_imports.py) | [VC-005](#vc-005), [VC-012](#vc-012) |
| [return-bounds](../../core/tests/integration/packages/returned_indices.py) | [VC-005](#vc-005), [VC-012](#vc-012) |
| [typed-holes](../../core/tests/integration/tooling/holes.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-012](#vc-012) |
| [family-arithmetic](../../core/tests/integration/source_forms/logical_calls.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-003](#vc-003), [VC-004](#vc-004), [VC-012](#vc-012), [VC-015](#vc-015), [VC-017](#vc-017) |
| [integer-domains](../tests/component/test_integer_domains.py) | [VC-001](#vc-001), [VC-012](#vc-012), [VC-015](#vc-015) |
| [private-value-signatures](../tests/component/test_private_value_signatures.py) | [VC-002](#vc-002), [VC-003](#vc-003), [VC-007](#vc-007), [VC-012](#vc-012), [VC-015](#vc-015) |
| [frame-places](../../core/tests/integration/source_forms/frame_places.py) | [VC-002](#vc-002), [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-012](#vc-012), [VC-013](#vc-013), [VC-015](#vc-015) |
| [ieee-bits](../../core/tests/integration/ieee_bits/check.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-013](#vc-013), [VC-015](#vc-015) |
| [package-signatures](../tests/component/test_package_signatures.py) | [VC-003](#vc-003), [VC-012](#vc-012), [VC-015](#vc-015), [VC-018](#vc-018), [VC-019](#vc-019) |
<!-- compatibility:end -->

## Resource coverage appendix

Each row describes a resource family the design aims to support. Read the middle column for the obligations the checker should track and the last column for the guarantees a driver or external system must supply. The [resource guide](../RESOURCES.md#evidence-and-implementation-boundary) identifies implementations and test evidence by family. The [SSH lifecycle](../../docs/vive/07-resources-and-ssh.md#ssh-lifecycle-contract) works through the proposed contract for sessions and their child channels.

<!-- resources:start -->
| ID / family | Obligations and common mistakes to catch | Driver or external boundary |
| --- | --- | --- |
| RP-01 — files and buffered writers | Close each handle; distinguish flush/sync from close; handle partial writes; prevent use after close and lost dirty-state errors | Filesystem durability and exact close-failure semantics are platform/driver contracts |
| RP-02 — sockets and duplex streams | Own both directions and the descriptor; distinguish EOF, half-close and full close; preserve short-transfer state | Peer response, delivery and connection termination require observations |
| RP-03 — SSH/TLS sessions and child channels | Enforce authentication state; close channels before parent sessions; prevent copied owners and escaping leases | Real authentication, crypto and remote closure need a concrete validated adapter |
| RP-04 — HTTP requests and response bodies | Finish, consume or abort a body under the client's policy; retain upload backing until done; return connections safely | Reuse, cancellation and protocol-version behavior belong to the client adapter |
| RP-05 — database connections and pool leases | Return a lease once; prevent use after return and outstanding work escaping into a reused connection | Server disconnect/recovery and pool health checks remain runtime concerns |
| RP-06 — transactions and savepoints | Commit, rollback or transfer pending responsibility; distinguish refused from unknown commit; discharge nested scopes correctly | Durability and exactly-once outcomes require authoritative storage/reconciliation assumptions |
| RP-07 — cursors, iterators and row views | Close the cursor; reject a row view after invalidating advance/reset; preserve transaction/snapshot dependencies | Real snapshot, isolation and storage guarantees need the engine contract |
| RP-08 — mutex/RW guards and critical sections | Release ownership; enforce read/edit exclusion, thread affinity and the guard's suspension policy | General deadlock freedom and scheduler fairness need separate arguments |
| RP-09 — semaphores, quotas and reservations | Return or consume each permit once; preserve accounting on refusal, timeout and cancellation | Admission policy, fairness and external quota authority are not automatic type results |
| RP-10 — scoped tasks and result observations | Scope owns child work; join/recover linear results; reject escaping borrows and premature parent cleanup | Blocking foreign work and panic/kill behavior require explicit support |
| RP-11 — channels and actor endpoints | Check payload/custody and protocol state; close valid ends; preserve pending messages and bounded backpressure | Network delivery/supervision and general distributed liveness are separate capabilities |
| RP-12 — subprocesses and pipes | Account for process handles and pipe ends; wait/reap or transfer a supervised child; order cancel/terminate/join | Signals, descendants and uninterruptible OS work need adapter policy |
| RP-13 — callbacks, subscriptions, watchers and timers | Unregister and establish the declared callback-drain condition before releasing captured data | Queued/reentrant callbacks need accurate runtime dispatch and quiescence semantics |
| RP-14 — GPU buffers, streams and events | Keep buffers/parents live through device work; respect stream/event ordering; reject early reuse or free | Device completion, context loss and SDK behavior need target-specific validation |
| RP-15 — completion I/O, DMA and pinned buffers | Track target completion, cancellation acknowledgement, operation tag and write grant separately; reject overlapping writes | Accurate backing identity, stable addresses and correctly attributed completions are assumptions |
| RP-16 — memory mappings and shared backing | Unmap only after loans end; distinguish mapping identity from shared physical backing; preserve device/file dependencies | Foreign aliases and concurrent external mutation cannot be inferred away |
| RP-17 — arenas, pools, keys and witnesses | Reject stale generations, invalidated indices and reset with live loans; handle finite-generation exhaustion | No promise of endless finite-key reuse plus permanent stale-key rejection |
| RP-18 — temporary files/directories and staged output | Delete, publish or transfer ownership on the right outcomes; retain partially completed output policy | Crash cleanup, atomic publication and persistence require filesystem/runtime support |
| RP-19 — resource-bearing records, sums and containers | Preserve field duties, selected-arm ownership and initialized prefixes; failed growth returns custody | User-defined terminal policies and concurrent mixing need explicit admitted support |
| RP-20 — foreign handles, plugins and exported loans | Pair with the correct allocator/releaser; validate representations; reject callback/borrow escape and invalid thread/unwind use | FFI wrappers and foreign implementations remain part of the trust boundary |
| RP-21 — remote leases and distributed lock tokens | Keep lease identity/epoch, renewal and release duties; reject stale local authority where modeled; expose uncertainty | Clock/expiry, fencing and authority behavior need an external protocol contract |
| RP-22 — secret-bearing contexts and key handles | Restrict copying/export and allowed use states; apply the declared disposal/zeroization policy | Erasure across copies, hardware, OS and side channels requires separate evidence |
| RP-23 — async streams, generators and pipelines | Finish or cancel/drain the producer; retain yielded-view dependencies; return outstanding buffers/results | Non-cooperating producers and external transport require explicit termination policy |
| RP-24 — thread-affine UI/media/device contexts | Dispose on an admitted thread/context after dependents; reject invalid transfer or suspension | Framework callbacks, device shutdown and platform lifetime rules need adapters |
<!-- resources:end -->

## Recovered-feature coverage appendix

When reviewing a change, follow the SF identifier in the first column to the obligation in the [feature guide](../FEATURES.md). The second column links to the shared language rules that govern it. For a specific program, use the [target profile](../../docs/spec/CPU.md) and the corresponding [conformance client](#cpu-conformance) to assess support.

<!-- features:start -->
| Feature guide | Shared rules |
| --- | --- |
| [SF-001](../FEATURES.md#sf-001) - Independent ownership and terminal-duty facts | [VC-004](#vc-004) |
| [SF-002](../FEATURES.md#sf-002) - Dependencies and shared-read/exclusive-edit footprints | [VC-005](#vc-005) |
| [SF-003](../FEATURES.md#sf-003) - Validity distinct from liveness | [VC-006](#vc-006) |
| [SF-004](../FEATURES.md#sf-004) - Representation, relocation, pinning and ABI facts | [VC-001](#vc-001), [VC-013](#vc-013) |
| [SF-005](../FEATURES.md#sf-005) - Transfer, sharing and suspension are separate mobility permissions | [VC-005](#vc-005), [VC-008](#vc-008), [VC-009](#vc-009) |
| [SF-006](../FEATURES.md#sf-006) - Values, owners and effects on every outcome | [VC-003](#vc-003) |
| [SF-007](../FEATURES.md#sf-007) - Compositional products, selected sum arms and generic wrappers | [VC-007](#vc-007), [VC-002](#vc-002), [VC-012](#vc-012), [VC-013](#vc-013), [VC-018](#vc-018), [VC-019](#vc-019) |
| [SF-008](../FEATURES.md#sf-008) - Unique ownership with explicit sharing; resource completion separate from reclamation | [VC-004](#vc-004) |
| [SF-009](../FEATURES.md#sf-009) - Applied, refused and unknown results carry different responsibility | [VC-003](#vc-003) |
| [SF-010](../FEATURES.md#sf-010) - Numeric domains and arithmetic policy separate from representation | [VC-001](#vc-001) |
| [SF-011](../FEATURES.md#sf-011) - Scoped child authority and disjoint editable captures | [VC-005](#vc-005), [VC-008](#vc-008) |
| [SF-012](../FEATURES.md#sf-012) - Scope owns jobs; observations can live in ordinary scoped collections | [VC-008](#vc-008) |
| [SF-013](../FEATURES.md#sf-013) - Linear task results require explicit join or recovery | [VC-008](#vc-008) |
| [SF-014](../FEATURES.md#sf-014) - Cancellation request, acknowledgement and target quiescence are distinct | [VC-009](#vc-009) |
| [SF-015](../FEATURES.md#sf-015) - Publication needs matching release/acquire and valid generations | [VC-010](#vc-010) |
| [SF-016](../FEATURES.md#sf-016) - Actual backing identity differs from pointer or close-token identity | [VC-005](#vc-005) |
| [SF-017](../FEATURES.md#sf-017) - Prefix safety plus explicit bounded session/network progress | [VC-010](#vc-010), [VC-015](#vc-015) |
| [SF-018](../FEATURES.md#sf-018) - Admitted mutable-slice traversal with exact logical indices | [VC-014](#vc-014) |
| [SF-019](../FEATURES.md#sf-019) - Scoped Rust traversal and safe serial spawn-refusal recovery | [VC-014](#vc-014) |
| [SF-020](../FEATURES.md#sf-020) - Finite split-view source and proved serial lowering | [VC-014](#vc-014) |
| [SF-021](../FEATURES.md#sf-021) - Idle-fork elision preserves sibling work and error outcomes | [VC-016](#vc-016) |
| [SF-022](../FEATURES.md#sf-022) - Resolved procedures, explicit outcomes, frames, laws and source maps | [VC-012](#vc-012), [VC-015](#vc-015) |
| [SF-023](../FEATURES.md#sf-023) - Required admission facts versus optional optimization evidence | [VC-016](#vc-016) |
| [SF-024](../FEATURES.md#sf-024) - Dense typed IR, index evidence, replayed lowering and bounded passes | [VC-019](#vc-019) |
| [SF-025](../FEATURES.md#sf-025) - Erase static brands/facts while retaining observable work | [VC-016](#vc-016), [VC-017](#vc-017) |
| [SF-026](../FEATURES.md#sf-026) - Share generic bodies only under semantic/representation compatibility | [VC-007](#vc-007), [VC-016](#vc-016) |
| [SF-027](../FEATURES.md#sf-027) - Matched useful-work, deployment and compiler-cost comparisons | [VC-017](#vc-017) |
| [SF-028](../FEATURES.md#sf-028) - First Defra slices: ordering and K-means traversal | [VC-013](#vc-013), [VC-014](#vc-014) |
| [SF-029](../FEATURES.md#sf-029) - Recursive index eligibility, scoring and order facts | [VC-013](#vc-013) |
| [SF-030](../FEATURES.md#sf-030) - Host-owned pure probe controller | [VC-011](#vc-011), [VC-015](#vc-015) |
| [SF-031](../FEATURES.md#sf-031) - Scan normalization, bounds and residual construction | [VC-011](#vc-011), [VC-013](#vc-013) |
| [SF-032](../FEATURES.md#sf-032) - Resource-bearing pull operators and worker/transaction handoffs | [VC-011](#vc-011), [VC-017](#vc-017) |
| [SF-033](../FEATURES.md#sf-033) - Feature-equivalent product deployment gate | [VC-017](#vc-017) |
| [SF-034](../FEATURES.md#sf-034) - Public Rust-host export for direct ordering views | [VC-013](#vc-013) |
| [SF-035](../FEATURES.md#sf-035) - Surface connector to the admitted traversal Plan | [VC-014](#vc-014) |
| [SF-036](../FEATURES.md#sf-036) - Source-to-Core positive and rejection examples at real call sites | [VC-015](#vc-015), [VC-018](#vc-018) |
| [SF-037](../FEATURES.md#sf-037) - Closed summaries contain every fact imported callers use | [VC-012](#vc-012) |
| [SF-038](../FEATURES.md#sf-038) - Preserve ancestry, source pins and separate proof boundaries | [VC-015](#vc-015), [VC-020](#vc-020) |
| [SF-039](../FEATURES.md#sf-039) - Generic owned records, vectors and indexed/keyed collections | [VC-007](#vc-007) |
| [SF-040](../FEATURES.md#sf-040) - Parallel deterministic type/effect/resource checking | [VC-019](#vc-019) |
| [SF-041](../FEATURES.md#sf-041) - General extensible resource protocols with SSH retained | [VC-011](#vc-011) |
| [SF-042](../FEATURES.md#sf-042) - At least 2x token efficiency versus matched direct Core | [VC-019](#vc-019) |
<!-- features:end -->

## Conformance and open boundaries

The [release checks](../../docs/spec/CPU.md#release-checks) run the current value and typed-procedure clients. The grammar probe checks syntax independently. Reference, generated C, provider cases and application recovery are separate observations. The scalar-0 controls and the [root numeric frontend](../../docs/vive/18-domain-frontend.md) keep their own evidence.

The general traversal Plan, device and external completion models have separate entry points and assumptions. The held-out whole-agent cost comparison remains open. A CPU application run cannot establish a general native correctness theorem or complete database parity.

## Qualification notes

Use the [CPU conformance table](#cpu-conformance) to find release checks for an implemented contract. For a past run, start with the case that answers your question. Each receipt identifies the source, tool revision and observations to which its result applies.

| Question | Evidence to inspect |
| --- | --- |
| Does an ordering policy return the same outcome when it captures a host root or reads fields directly? | [Source policy](../tests/host-ordering/algorithm/CONTRACT.md), [captured roots](../tests/host-ordering/captured/README.md) and [direct fields](../tests/host-ordering/fields/README.md) reuse 36 stable input histories. Compare root selection, callback counts and trap behavior separately. |
| What did the Source and Core accessor policies return? | The [Source receipt](../../docs/research/results/host-post-scalar-source/summary.json) covers the original histories. The [Core receipt](../../docs/research/results/host-core-comparison/summary.json) also covers 14 controlled histories. |
| Which outcomes crossed a native boundary with compound inputs? | The [compound-input qualification](../tests/records/native-outcome-inputs/QUALIFIED.json) compares Reference, pointer and generated-value callers on twelve reused histories. Inspect the build provenance for each replay. |
| Who may open a private resource? | Its defining Core module can construct and open the type. Importers transfer it opaquely. The [owned-wrapper plan](../design/owned-wrappers.md) tracks the separate Surface design. |

The [full qualification notes at 6110b259](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/spec/SPEC.md#qualification-notes) retain the original counts, tool revisions, failed attempts and limits. Repeated execution of the same input history tests another implementation or build. Count that history once when reporting coverage.
