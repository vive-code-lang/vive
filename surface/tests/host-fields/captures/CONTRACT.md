# Function-scoped host field captures

**Selected candidate; implementation and independent qualification pending.**
This [#354](https://github.com/vive-code-lang/vive/issues/354) candidate extends
#74 by explicitly retaining selected borrowed host handles.
It does not make arbitrary getters pure, add a public view type or establish
full retained-Core ordering parity. Root owns integration; independent Sources,
manual forecasts and diagnostic choices precede compiler implementation.

## Source and scope

```vive
pub run(view order:host Order)->Count {
    view items := order.conditions;
    return Count(items.len);
}
```

The new `view name := field_path;` statements form a **leading declaration prefix**
of the function outer block. Reject declarations after any ordinary statement.
This bounded development-profile restriction does not settle general S0 scope
design. Initializers start from an actual explicit incoming read-only host root
and contain one or more exact host-record field steps. The final kind must be a
host record or host slice, including slice.str. No indexed initializer, call,
computed value, bare-name copy, capture-from-capture initializer,
text/word/Bool capture, annotation, rebind or assignment is admitted.
Ordinary grouping of the same field expression does not invent a new value.

Captures live until the current function returns or traps. They are unavailable
before declaration and outside that function. Reject captures in nested blocks,
if/match arms, loop bodies and pattern fallbacks. Existing duplicate/shadow and
unreachable-statement rules remain. No capture is initialized conditionally.

A captured record or slice may serve only as a root for existing checked field,
length, indexed scalar and direct text-comparison paths. Existing per-path index,
leaf, numeric-domain and comparison-only text limits remain unchanged. Captured
handles cannot be copied into ordinary locals, passed as helper actuals, packed
into records/outcomes, returned or exposed in signatures. Existing whole incoming
root helper forwarding stays distinct. No child values, public types, mutation,
resource mixtures, aliases through ordinary values or escaping loans are added.

## Identity, reuse and authority

Resolve the actual incoming Binding and exact canonical checked host schema at
every initializer step. Use only the complete fresh public hostView closure;
missing/private/malformed/transitively absent schemas grant no authority.
Retain ordered schema/API/context dependencies under existing source/provider
freshness. Equal-shaped Source records or host names do not confer access.

Use an internal captured-view contract distinct from incoming HostType and from
Source value types. This distinction must prevent whole-root argument admission
from silently accepting a captured child. Rebuild capture facts from current
source, schema and Binding identities, without cached approval. Context must
retain the underlying canonical host closure without inventing a public type.

Evaluate each initializer once, in source declaration order. A later rooted read
uses the selected handle rather than rerunning its initializer callbacks. This
is explicit descriptor capture, not a deep data snapshot or purity promise.
The borrowed record/slice backing must remain valid and stable for the complete
synchronous call. Capture does not freeze arbitrary interior state or authorize
later invalidation, mutation or provider lifetime shortcuts.

## Initialization and LIFO settlement

All initializer steps are existing nonrefusing Core field reads. Use exact typed
vacant temporaries; after complete extraction, settle unused prefix temporaries,
then publish the final captured handle. Earlier captures are already live.
No initializer get, scalar domain guard or fallible helper is admitted in this
phase. External callback panic/unwind is not a modeled Source cleanup guarantee.
A future fallible initializer needs its own partial-initialization contract.

Subsequent scalar/index/helper/domain traps clear initialized captures in reverse
declaration order, then take the prior trap continuation. Expression-local path
cleanup runs before function capture cleanup; it must not clear a captured root
as if it were a temporary. Failed get destinations remain vacant and are not
cleared. Capture slots receive no numeric initialization or word-only cleanup.

Normal return evaluates and guards its scalar/copyable-outcome result first,
then clears this function's captures LIFO before its return continuation.
No captured handle is part of that result. A trap during result evaluation takes
the same capture cleanup. Outer captures remain live through loop zero-iteration,
break, continue and backedges; nested declaration is forbidden, so no body-local
capture survives an iteration or requires a new loop duty.

An inline callee's successful return clears only the callee's captures; caller
captures remain initialized. A callee trap settles its captures before the
caller's existing failure cleanup. Shared procedures keep the same separation
through their checked call frames. Root inputs/backing remain retained; clearing
a borrowed descriptor ends its local use, not the backing's lifetime.

## Limits, evidence and deferrals

Keep semantic depth64, source/node, 256-slot, call and emitted-line budgets.
Use existing Core field/clear/types, frame admission and borrowed native ABI;
no Core instruction, getter-purity fact or deployment runtime is added.
Reference values, safe Rust lifetimes, provider stability, native FFI/layout and
compilers retain their separate assumptions. Callback observations do not prove
physical-load counts or a native refinement theorem.

Freeze independent record/slice captures, repeated rooted reads/callbacks,
multiple-capture order, guards and return traps, loop break/continue retention,
inline/shared caller/callee boundaries, exact nominal/closure and escape refusals.
Retain existing paths, Bytes and Source value behavior. Run actual Core/Reference
and original-object native Rust with first failures and output sentinels kept.

This phase can retain root prefetches only. Indexed and nested-block captures,
text aliases, arbitrary initializer effects and full retained-Core loop matching
remain deferred. Source Count bounds, get-trap versus Reply.Err0 transport and
complete cost/ordering parity are not changed or proved by this contract.
