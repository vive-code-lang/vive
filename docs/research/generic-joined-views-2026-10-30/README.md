# Generic joined readers and inferred scalar requirements

This manual review covers generic-reader source `59b59cf7e6dac52285f0054b40edb99cd52719c7`, tree `971cee715d48c827fd65e1f0108a8ec8a7f7eff2`, and its separate proof-only follow-on `558270e84b31272f69bb1f703780e5d79755ed01`, tree `f8cdf2ccc2b0264775ef629c7eb2c4fe8842c40c`. Their predecessor is the concrete-view release `b2d6beb82d51d8dbba68562078cb757d0643ed65`. The [earlier scalar-view note](../incoming-scalar-views-2026-10-30/README.md) records the backing-loan and native boundaries. This extension lets an ordinary generic helper lend incoming views to joined workers and infers which type arguments must become plain scalars.

The library supplies the helper bodies and chooses their implementations. The compiler propagates their requirements through checked calls. There is no new user-declared sharing marker in this change. The Vector example's existing `T:key` bound serves equality; its joined-read requirement is inferred separately.

## A generic library helper

The maintained admission fixture contains this pattern:

```vive
import storage

private proc occupied<T> in data:slice<T> ok = err =
  locals item:ref<T>
  slice.get item data 0 ?
  drop item
  return ok
end

private proc joined<T> in left:slice<T> right:slice<T> ok = err =
  parallel occupied<T> left | occupied<T> right -> done done done done done
done: return ok
end

private proc relay<U,Unused> in left:slice<U> right:slice<U> ok = err =
  call joined<U> left right ?
  return ok
end
```

`joined<T>` borrows two incoming live view slots. It contributes the requirement that T become a scalar. `relay<U,Unused>` translates that requirement to U; it does not constrain the unused parameter. A concrete call with `relay<word,owner>` satisfies the scalar requirement. A call with `relay<owner,owner>` fails at the used element argument even though a whole owner is mobile. The fixture also preserves the requirement that the two worker arguments occupy distinct slots; overlapping read-only backing is a separate question from slot identity.

Procedure privacy grants no borrowing exception. The admission rule inspects the original argument prefix and each argument's live declaration state. A directly captured local view or vacant formal does not become eligible through generic inference. A synchronous helper can receive a locally backed view as an ordinary argument, then join its workers before returning to its caller.

## Compiler and library responsibilities

| Concern | Library defines | Compiler enforces |
| --- | --- | --- |
| Vector operations | Alias, constructors, growth policy, slice helpers and ordinary procedure bodies | Primitive buffer/ref/slice operations and declared backing loans |
| Generic reader | Algorithm, element use and calls to other helpers | Separate inferred scalar and mobile requirements at used type arguments |
| Equality | Use of existing key-bound equality in a helper body | Ordinary equality/type rules; key membership does not imply scalar sharing |
| Method selection | Exact serial or joined implementation | Selected concrete body, matching formals and safety checking after specialization |
| Joined lifetime | Helper structure and explicit releases | Incoming-live eligibility, whole-slot separation, loan preservation and synchronous join rules |

`scalarParams` admits word or floating types with no further demand, or an open type variable with a deferred demand. It rejects owners, buffers, nested views and nominal records as scalar elements. Current `IEEE.Precision` has binary32 and binary64, so the closed set is word/f32/f64. A later addition to the general `Ty.isScalar` predicate does not by itself extend this separate joined-element classifier.

Mobility answers whether custody can cross a worker or transport boundary. Scalar eligibility answers whether the element can be shared through this joined-view rule. Neither property substitutes for the other. If one type parameter is used in both ways, both requirements are checked. An unused phantom argument acquires neither requirement merely because another argument is used.

## Selected implementations and concrete entries

Ordinary call resolution checks type arity and confines variables to the caller's declared parameters before the demand pass records callee-to-actual bindings. Parallel syntax lowers to ordinary named worker calls, so those reachable edges enter the same collection. A concrete invalid actual fails collection before the pass projects remaining variable demands onto the caller's parameters. A monomorphic caller cannot discard the error by having no parameters of its own.

Exact method bindings select ordinary concrete checked bodies. Defaults and generated specializations append or clone concrete bodies and run the safety pass on the resulting graph. A serial implementation for a resource type can therefore satisfy an ordinary generic wrapper without granting that resource shared-view eligibility: the selected implementation never reaches a joined reader. A selected default that does reach one retains its scalar obligation.

Export and evaluation require a nongeneric entry procedure. Concrete lowering either reuses an eligible closed source graph or clones and rechecks its image. The source-reuse path excludes unresolved generic instances and method calls. There is no entry-side type tuple that can silently instantiate an accepted open generic reader with owner after admission. The separate RustHost leaf frontend rejects call/fork forms; it supplies no alternate route into this joined Values program.

## What the model proves

The pass keeps two demand sets per procedure and repeatedly forwards them over the represented calls. Declared variable names survive caller projection; concrete types validate first. Recursive call edges use the same simultaneous propagation. The close operation accepts only a real fixed point and rejects fuel exhaustion. Its finite-bit fuel bound has a manual source argument; this change adds no mechanized sufficiency or convergence theorem.

At the original generic source, `fixed_call_scalar` proves that a selected concrete binding is scalar when the pass returned a fixed point and the callee parameter remains scalar-demanded there. Its hypotheses already include the caller node, stored call, binding and final demand membership. It does not itself prove how a direct demand reaches that final membership.

The separate proof-only follow-on adds `ScalarPath`. A path starts at the first name-selected node's declared direct demand. Every forwarding step requires a selected caller node, a declared caller parameter, a stored call and its exact variable binding. Finite paths may revisit recursive nodes; an ungrounded cycle alone supplies no path. `fixed_scalar_path` derives final membership from that path and successful solver return, without assuming final membership. `fixed_path_concrete_form` then concludes exactly word or IEEE scalar for a represented nonvariable actual into the path. This is direct-demand preservation along the stated paths, rather than a promise to retain arbitrary initial seed bits.

The added material consists of proofs, one proposition-valued path definition and axiom-print requests. Existing executable definitions are unchanged. It adds no fuel-sufficiency or elaboration-completeness theorem. The source review traces checking and lowering separately; it is not an end-to-end compiler proof or a native alias/lifetime theorem.

No concrete bypass was found in the selected ordinary-call, method/default/generated, transport and export/evaluation paths. This conclusion comes from manual source review. Producer proof/native qualification remains separately attributed; this review ran no compiler, proof, test, exporter or native program. The change introduces no wider typed host interface and no general sharing permission for document or transaction resources.

For DefraDB, this supports one library reader over scalar IDs, offsets or scores while preserving the backing's loan through the join. Resource-bearing rows and transactions still use their own checked protocols. Their ability to move between workers does not make a borrowed resource element eligible for this scalar rule.

## Source map

All links below use the reviewed Git revision:

- [Requirements, classification and fixed point](https://github.com/vive-code-lang/vive/blob/59b59cf7e6dac52285f0054b40edb99cd52719c7/core/Vive/Values/Parallel.lean): scalar forms 101–114, collection 120–184, capture/forwarding 186–236, fixed-point result 267–302.
- [Call resolution](https://github.com/vive-code-lang/vive/blob/59b59cf7e6dac52285f0054b40edb99cd52719c7/core/Vive/Values/Check/Arguments.lean):125–172; [variable scope](https://github.com/vive-code-lang/vive/blob/59b59cf7e6dac52285f0054b40edb99cd52719c7/core/Vive/Values/Check/Operands.lean):16–29.
- [Exact methods](https://github.com/vive-code-lang/vive/blob/59b59cf7e6dac52285f0054b40edb99cd52719c7/core/Vive/Values/Methods.lean):32–52; [selected default bodies](https://github.com/vive-code-lang/vive/blob/59b59cf7e6dac52285f0054b40edb99cd52719c7/core/Vive/Values/AdmissionInstances.lean):13–33,60–79; [safety recheck](https://github.com/vive-code-lang/vive/blob/59b59cf7e6dac52285f0054b40edb99cd52719c7/core/Vive/Values/Check.lean):79–101.
- [Concrete entry and source-reuse rules](https://github.com/vive-code-lang/vive/blob/59b59cf7e6dac52285f0054b40edb99cd52719c7/core/Vive/Values/KeyLower/SourceGraph.lean):27–68; [closed-image recheck](https://github.com/vive-code-lang/vive/blob/59b59cf7e6dac52285f0054b40edb99cd52719c7/core/Vive/Values/KeyLower.lean):47–51,82–97.
- [Successful fixed-point property](https://github.com/vive-code-lang/vive/blob/59b59cf7e6dac52285f0054b40edb99cd52719c7/core/Vive/Values/Disposal.lean):40–60; [generic Vector example](https://github.com/vive-code-lang/vive/blob/59b59cf7e6dac52285f0054b40edb99cd52719c7/core/bench/concurrency/joined-scalar-views/vector.vive); [maintained admission fixture](https://github.com/vive-code-lang/vive/blob/59b59cf7e6dac52285f0054b40edb99cd52719c7/core/bench/concurrency/mobile-buffer/admission.py):68–90.
- [Separate demand-path proof](https://github.com/vive-code-lang/vive/blob/558270e84b31272f69bb1f703780e5d79755ed01/core/Vive/Values/Parallel.lean): selected lookup 317–342, declared paths 346–355, final membership 359–375 and concrete forms 379–386.

## Later proof result: bounded, least inference

[The published inference proofs](https://github.com/vive-code-lang/vive/blob/5fdbb10ae6af0fe172646694080c3af905659071/core/Vive/Values/Parallel.lean) preserve the earlier snapshots above. After successful construction of all actual checked-procedure nodes, `Budget.checked_budget` proves that the production closure's existing budget `1 + Σ 2 × declared type-parameter occurrences` suffices from its exact projected direct-demand seed. The closure reaches a genuine fixed point or the first failing pass's error; duplicate names do not require a uniqueness premise. This closes the earlier fuel-sufficiency limitation for that production closure.

`principal_requirements` and `admits_iff_solution` establish least mobile/scalar first-match lookup lists under `Sublist`, and closure success exactly when the recorded equations have a fixed assignment. An ungrounded recursive cycle need not invent a requirement. These results require that exact construction/seed and concern the recorded equations; extraction completeness, whole-source acceptance, elaboration and native refinement remain separate. The earlier source and qualification pins above retain their historical scope.
