# Closed scalar auxiliary parameters in private numeric templates

This bounded extension is implemented and qualified in the development compiler
at45a7. Read the [qualification](../tests/inference/private-numeric-generics/auxiliary/QUALIFIED.md).
Paired draft275/contract287 records the extension. The independent [packet](../tests/inference/private-numeric-generics/auxiliary/CONTRACT.md)
is frozen at `56f6bb86b9cadd00b1ef9f02898e35e3f9230405` before implementation.

Allow one NumericDomain binder T and result exactly T, with explicitly typed
value parameters that are either T or a closed scalar Bool/domain contract.
For example, `choose[T](condition:Bool,a:T,b:T)->T` separates a closed condition
from its inferred numeric values. `adjust[T](value:T,extra:Count)->T` preserves
the closed Count identity and requires explicit T(extra) conversion in its body.
No new spelling is needed. Unmarked private inference stays monomorphic.

Create one fresh T cell per call. Only T positions and the result share it;
closed auxiliary positions use fresh cells anchored to their declared types.
Private input discovery must propagate the same distinction without treating
Bool as NumericDomain. Resolve free closed names with ordinary module authority.
An instance key stays defining declaration plus exact nominal T because closed
parameter contracts cannot vary between calls. Keep every requested body check,
original call graph, purity and budgets. Preserve existing zero-argument and
result-only schemes; do not add an unrelated at-least-one-T-input rule.

Every parameter must have explicit value access and a scalar contract. Unknown
closed names receive ordinary S_TYPE errors; non-scalar records/outcomes,
owners, hosts, views and broader kinds remain excluded. Public/provider/framed
or effectful generic definitions remain excluded. No Core IR, native ABI,
semantic numeric default or cross-nominal sharing changes are needed.

The packet has eight literal histories and four refusal fixtures. An unused
ordinary helper must infer Bool through the closed parameter without a typed
caller supplying that information first. Candidate/control APIs match. Dynamic
Byte overflow remains a trap even though its auxiliary Count input is valid.
Wrong closed nominal and conflicting T inputs refuse S_TYPE; a Result auxiliary
refuses S_UNSUPPORTED; an unknown closed nominal refuses S_TYPE.

Actual baseline at 56f6/tools2512: candidate check exits2/S_UNSUPPORTED at the
declaration all-T gate; concrete control checks0 with nine functions. The
baseline outer process exits0 because these statuses were frozen expectations.
Raw receipt: /tmp/vive-template-auxiliary-baseline-20261117/report.json.

Implement declaration admission, checked template parameter contracts, real
argument constraints and PrivateInputs together. Validate standalone admission
and exact inference/refusals first, then both native modes/O0/O2. Package lexical
resolution should reuse the same closed scheme; qualify its route separately.
Review both specs and compatibility rules before granting this extension.
No performance, binary-size, whole-agent token or native theorem claim follows.
