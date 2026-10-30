# Joined-worker receiver: exact58ab source audit

Source pin: `58ab612edab4dd565dcfb68b76440b0e1a567689` (commit), tree `87f3ae14c4ab18d3f477cc000c7dc20389d0d006`, parent `1cff383bc8b7d8cc19916f2abd042bc24ffc1bc3`. Read with Git object access from `/tmp/vive-core-sibling-loans-01a16eb3/range-dispatch`. All line pointers below are paths under `core/` at that exact pin. This audit concerns typed-storage `parallel`; it does not certify the existing executable or its executions.

## Dispatch and refusal

`Vive/Values/Native/Instructions.lean:147-169` emits one physical pthread start per binary joined site. The left procedure runs in the child; the right runs in the caller. A nonzero `pthread_create` result jumps directly to the site's authored `unstarted` label before either worker invocation. There is no second pthread start within that site, no sequential fallback there, and no automatic conversion of the refusal into a modeled fault. Frame initialization only captures addresses/read-only scalar values and initializes the private outcome bit (`142-169`).

The reference instruction is `Reference/Primitive.lean:230`: joinStart returns its policy bit with unchanged slots and memory. The checker similarly returns the incoming state on both gate edges (`Check/Effects.lean:80-83`). The source meaning is the separate untouched fifth continuation, distinct from the first four worker-exit combinations (`spec/SPEC.md:661-665`; `Parallel.lean:28-51`). In particular, `neither` means both workers returned refusal and can have their declared post-call effects; `unstarted` means neither ran.

An authored unstarted block can return an ordinary outcome or execute `fault`. Only reaching that explicit fault starts modeled fault unwinding. Ordinary refusal does not insert cleanup (`spec/SPEC.md:188,608`).

## First versus second denied start and outstanding siblings

- Within one binary site there is only one start attempt. Any scenario described as the second physical start must concern a different or nested dispatch occurrence.
- For sequential parent sites, the first successful site's join occurs before its continuation can reach the second site's start. A denied second start therefore has no child still outstanding from the first site. The authored unstarted branch determines whether later callback code is reached.
- For nested sites, the nested refusal takes that nested site's unstarted edge. If it returns ordinarily, the enclosing right arm returns and the enclosing code joins its already-started left child before selecting the outer continuation. There is no automatic cancellation of the sibling. If either arm does not return, this source supplies no progress or eventual-join guarantee.
- A nested unstarted-to-fault path inside an outer worker is not admitted: worker checks reject transitively fault-capable procedures (`Parallel.lean:77-80,132-145,166-173`; `CallEffects.lean:38-67`). If both arms contain nested starts, source semantics does not establish which concurrent nested attempt has the next global pthread-create ordinal.

At a successfully started site, the right call is followed unconditionally by pthread_join, then by selection from both/left_only/right_only/neither (`Native/Instructions.lean:167-169`). This assumes the worker/provider obeys its ordinary-return contract and the host calls function correctly. A pthread_join error calls abort rather than modeled cleanup. The started child's cancellation-disable failure also aborts (`155-158`).

## Retained parent and suspended-caller owners

The gate preserves uncaptured parent slots. Ordinary argument checking and the mobility pass apply to the explicitly listed worker slots, so retaining a parent owner and a left-side view does not itself transfer either to independent word workers. Existing loans still prohibit mutation/movement of a captured ancestor (`spec/SPEC.md:284,663`).

For an explicit fault, `Check/Flow.lean:92-100` computes the live owning slots in reverse declaration order; moved/vacant slots are omitted. Borrowed views are not owning roots (`IR/Declarations.lean:82-89`). Native instructions use this checked plan and exclude actual arguments already entrusted to a faulting callee (`Native/Instructions.lean:85-101`). Worker-body fault blocks drop that plan and return -1 (`Native/WorkerBody.lean:385-387,482-484`). A fault-capable ordinary call tests negative status and jumps to its own remaining-owner cleanup, rather than either ordinary continuation (`Native/Instructions.lean:500-506`). Thus a later callback fault propagates through suspended callers, disposing their retained owning slots while avoiding a second disposal of transferred actuals.

The reference machine makes the same structural distinction: ordinary return restores actuals and resumes the selected continuation; explicit fault releases the current frame and saved callers and stops (`Reference/Machine.lean:32-33,50-68`). Borrowed references/slices release no referent, while owning records/buffers/indexed storage recursively release their owned contents (`Reference/Primitive.lean:147-159`). The native drop renderer skips views, uses the primitive owner drop, and reverses record fields and initialized buffer elements (`CLayout/Types.lean:130-135`; `CLayout.lean:18-38`). A terminating frame needs no implicit view finalizer.

These are the existing compiler-supplied ordinary disposers. A mandatory resource or recursively containing value has no implicit disposer, and reachable fault sites propagate that obligation into suspended callers (`IR/Declarations.lean:164-174`; `Disposal.lean:84-114`; `spec/SPEC.md:608`). This audit proposes no destructor or resource-protocol extension.

For scalar native exports, the wrapper accepts only internal success status1 when the root may fault; refusal0 and fault-1 both produce public false without publishing result words. Concurrent entries disable cancellation around execution, settlement and success publication, then restore the caller's prior state (`Native/HostABI.lean:105-117`; concurrency selection `Native.lean:132-143`). The public bool therefore cannot alone distinguish ordinary refusal from modeled fault.

## Static view-capture admission

`Parallel.lean:56-66` admits scalar/primitive-owner captures, recursively mobile whole buffers/slots and appropriate nominal fields. Its fallback excludes ref, slice, bytes and other borrowed views; named anchors and paired fields are explicitly excluded. `132-145` applies this check to each actual worker slot, and `Check.lean:78-79` invokes the disposal and parallel passes. A direct attempt to pass the retained view to a worker must therefore fail admission, even though the workers are joined. A private mobile marker on a wrapper cannot bypass the recursive view restriction. This is a source/checker-rule conclusion, not an observed diagnostic from the independent probe.

## Scope and design limits

The existing reference policy has one fixed `admitParallel : Bool` (`Reference/Primitive.lean:13-17`), not a per-attempt denial selector. It can exercise untouched refusal but cannot itself script a first dispatch succeeding and a second refusing. This limits its use as an exact oracle for a mixed physical-denial history; it does not change the checker-admitted fifth edge. No new gate or required API change follows from this observation.

The precise typed rule uses one child plus the caller; the summary phrase about two joined pthread workers (`spec/SPEC.md:1306`) must not be interpreted as two pthread_create calls. The separate System runtime helper (`runtime/runtime.c:152-162`) has a different refusal/fallback policy and is not the typed emitter above.

The separate owning-export route explicitly rejects reachable Fault and any parallel gate (`Vive/Values/Native.lean:88-91`). A scalar host entry can still create and retain owners internally; these findings must not be promoted to an owning-host ABI accepting external owners.

No producer results, native observations, probe source, compiler build, tests, execution or timing were read or run. C rendering/toolchain/OS behavior and declared foreign threadsafe/nounwind contracts remain trusted. Arbitrary foreign traps, abort, forced termination, nonreturning workers and failed host runtime calls do not acquire modeled fault cleanup by analogy (`spec/SPEC.md:674`; `Check.lean:96-99`). The exact caller's dispatch-site order and authored refusal-to-fault mapping remain matters for the separately owned client witness.
