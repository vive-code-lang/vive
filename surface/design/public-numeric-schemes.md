# Public numeric schemes across Source modules

The bounded development implementation now has focused admission/tooling and
concrete Reference/native qualification. Read the [qualified scope](../tests/inference/public-numeric-schemes/QUALIFIED.md).
A later broad regression attempt remains incomplete under [#459](https://github.com/vive-code-lang/vive/issues/459);
this is not a production or full-suite completion claim.
Reuse the existing exact nominal instance pass; no second backend or generic
native ABI is needed. The private-template and closed-auxiliary qualifications
remain separate evidence.

A public Source definition may expose one numeric binder, explicit value inputs
using that binder or closed scalar contracts, and a result exactly that binder.
Its definition is a scheme, not a universally checked function. A zero-instance
library must report deferred dependent typing. Before admitting it, resolve its
free names in the defining module, validate body shape and closed auxiliary
visibility, and check purity and the original acyclic/depth-limited call graph.
An unused public scheme must not bypass provider/effect checks. An unused private
scheme keeps its current refusal. Every requested exact nominal instance still
undergoes ordinary body, domain, effect and call admission.

Use canonical public declaration authority from the linked graph. Imported
functions deliberately lose their local `isPublic` flag, so that flag cannot
identify a reusable exported scheme. A caller-private numeric domain may be an
internal instance behind a closed concrete public wrapper; it does not become a
new exported library type. Equal ranges do not merge nominal identities.

Describe schemes separately in the public API and authoring tools: binder kind,
parameter/result relationships, fixed auxiliary contracts, deferred checking and
checked instance origins. Keep original schemes and generated workers outside
native entry selection. Public concrete wrapper ABI stays unchanged. Header
fingerprints describe headers; complete defining Source/dependency revisions
must invalidate instances after body changes. Equal API headers never authorize
stale instance reuse. Required semantic admission facts stay independent of
optional optimization summaries, as in the [value transport review](../../docs/research/value-use-and-call-transport.md).

## Literal requirements are contextual

Six private-template admission probes used prebuilt `45a7fc26f`, with Core
admission explicitly not run. At `Positive = 2..9`, `return n+1;` unexpectedly
admitted: the frozen forecast of `S_CONSTANT` was wrong. Maximum and explicit
`T(Word(n)+1)` also admitted. Separate `return 1;`, `stored:T := 1; return n+stored;`
and `return n+T(1);` probes refused `S_CONSTANT`. Preserve that first counterexample;
do not add an incorrect rule requiring every arithmetic literal to belong to T.
`Elaboration/Constants.lean` distinguishes operand carriers from stored, returned
and converted values. These probes establish no public scheme support or runtime
outcomes. Preserve their original receipts when qualifying this proposal.

## Independent acceptance before implementation

Freeze a library, two clients, explicit concrete controls and literal outcomes.
Cover Count/Byte and equal-bound distinct nominals, caller-private T, repeated
aliases of one canonical scheme, closed Bool/domain auxiliaries and original
instance budgets. Distinguish unused public and private schemes; reject hidden
auxiliary types, private imports, unsupported kinds and provider/effect reachability.
Include a valid requested body beside a stored-literal instance refusal.

Qualify Source API/context first, then actual checked Core, Reference and native
concrete exports. Normal edits must invalidate body/helper/domain dependencies,
refuse stale revisions without publication and restore exact bytes. Public
compiled-artifact scheme transport, unrestricted kinds, owning generics,
automatic instance sharing and whole-agent cost gains remain separate gates.

The frozen packet is at `2004ff8cf`. Its pre-change baseline with tools45a7
rejects the candidate2/S_UNSUPPORTED at the old private-header gate and admits
the concrete control0/fourteen functions. Both explicitly leave Core admission
not run. Provider prerequisites are corrected additively at `7bea0f420`; their
three original failures remain in PROVIDER-ADOPTION.json.
