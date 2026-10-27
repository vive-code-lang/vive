# First cleanup binding controls

`cases.json` freezes 17 eligibility expectations before the binding validator. The default roles select an acquisition, retained-owner read and consuming finalizer from the **public checked Core query**. The JSON is a test input format, not a finalized library declaration syntax. Source-level `using` and error-policy forms remain under review.

`library.vive` contains admitted Core procedures for every case. A rejection in this corpus means that a contract does not fit the first bounded Surface cleanup profile; it does not mean the Core procedure is invalid. The six accepted cases cover an opaque resource, different formal order, an ordinary private record containing a resource, shared success/error word output, and scalar status output initialized on both acquisition/finalization exits. No rule may infer disposability from `resource: false`.

The rejected cases cover hidden procedures, wrong role names, unmapped inputs, custody returned after acquisition refusal, nominal mismatch, a borrowed view substituted for an owner, retained close refusal, a replacement owner from close, generic contracts, missing error contracts and word-erased ownership. Error labels identify the failing binding obligation and are frozen before implementation.

Role names select actual formals; their positions come from Core's declaration order. All fields and every live outcome matter. A validator cannot ignore an extra output owner, infer zero as success, or turn a retained refusal into a consumed close. A complete generated client must still pass Core admission. Reading declarations grants no foreign execution authority and proves no external action.

The [13-case exit policy](../resources/README.md#early-returns-and-modeled-traps) remains the independent runtime baseline for later generated cleanup. The internal role validator now passes all 17 frozen cases through the actual public Core query. It also preserves reordered call arguments, rejects missing actual slots, and keeps validated call records independent of subsequent mutation of input JSON. It does not implement Surface resources, choose a final syntax, or establish cancellation/native-fault cleanup.


```sh
python3 surface/tests/bindings/replay.py --lake /path/to/pinned/lake --report /tmp/surface-bindings.json
```

The implementation is an internal eligibility check, not a new user-facing binding language. Explicit finalizer selection remains required; the compiler must never guess a terminal action from its name or from the existence of one consuming procedure. Source policy and error propagation are staged separately.

The [retained binding evidence](../../../docs/spec/results/surface-bindings.json) records the observed eligibility codes and immutable call layouts at their actual replay base.
