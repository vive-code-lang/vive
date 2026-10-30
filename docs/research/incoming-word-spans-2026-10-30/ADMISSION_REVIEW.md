# Frozen incoming-span candidate: source review

Frozen source is `66f725ce1d776124acf511e5f55f57e95a4ec61d`, parent `66e8991b15a26e318097fada438d1f34731685bd`. The second manual pass reviewed exact Git-exported `Parallel.lean` and `Check/Effects.lean`; their cited line numbers refer to that source. It used the supporting type/loan/call definitions reviewed at baseline `bb4a59095369dc6db7ec940e81a1f0c1b2ba0499`. DefraLens then checked the actual candidate dependencies: those definitions and effect branches are unchanged; the only supporting import refinement is `Vive.Values.IR` to `Vive.Values.IR.Program` in `Instantiation.lean`. Source carry is recorded in the [main review](README.md).

## Disposition

No source defect found in the reviewed narrow admission change or in the stated backing theorem. The important boundary is per-procedure incoming formals, not ultimate host provenance: a synchronous helper may receive a locally derived span and then use that incoming formal in its own joined parallel. “Local direct captures remain excluded” is accurate; “no locally backed span can reach a worker” would overstate the change.

This is manual source review only. No candidate compiler/checker/export/proof/test/native execution occurred. Owner-reported targeted builds are not treated here as a normal full candidate build or independent validation.

## Admission boundary

Candidate `Parallel.node:143–147` exempts a captured slot only when all three conditions hold: its index is in the current procedure's original argument prefix, its declaration is live, and its type satisfies `isHostView`. Baseline `IR/Declarations.lean:75–83` defines that predicate as span, bytes or mutbytes, separately from the broader borrowed predicate.

| Capture at the current parallel site | Source-level consequence |
| --- | --- |
| Original live word-span formal | Newly exempt from the mobility requirement. |
| Original live bytes/mutbytes formal | Retains the prior exemption. |
| A local span or local byte view | Not exempt: local index is outside the argument prefix. `mobileParams:56–66` still rejects its borrowed constructor. |
| Incoming or local typed `slice<T>` / `ref<T>` | Not a host view and still rejected by `mobileParams`; word span is not `slice<word>`. |
| Generic formal of type variable T | Not classified as a concrete host view; `mobileParams:59` introduces T's mobility obligation. |
| Repeated actual slot across arms | Still rejected by `Parallel.site:45–47`, before the exception can help. Distinct slot indices can nevertheless have overlapping read-only backing. |

`mobileParams:56–66` is unchanged in the exported candidate: span has not been declared generally mobile. `calledDemands:95–101` and forwarding at `158–164` still propagate only used generic mobility obligations; unused phantom parameters are not newly constrained. The exception does not create detached work or change the ordinary named whole-call topology at `site:31–51`. These are conclusions about this admission pass, subject to the existing ordinary argument/type/flow checks.

## Ordinary helpers receiving local views

A caller can create local span L from owner O, then pass L to an ordinary synchronous helper whose original live formal is a span. Within that helper, the formal satisfies `node:146`, even though its backing originated in the caller. That helper can therefore use the formal in its own joined parallel. Directly capturing L in the original caller still fails the local-slot mobility path.

This distinction follows from the source predicates; it is not a newly executed acceptance witness. The composition relies on existing call/loan rules:

- Candidate `Effects:149–151` creates `.borrowed src` for `openSpan`; nested projections retain immediate parents. Baseline `Loans.lean:67–81` defines a chain of those `.borrowed` edges and proves it leaves a loan protecting the root.
- Candidate `Effects:199–206` checks the actual's occupancy on a call. With an ordinary borrowed input formal and no `loanFrom`, the nonborrowed transfer branch at `238–243` is skipped, so the caller's loan state is retained in both outgoing states.
- Baseline `Check/SlotDeclarations.lean:84–85` requires ordinary borrowed inputs live on both exits. `Reference/Machine.lean:61–68` suspends the caller in a continuation while entering a call; `Reference/ParallelReturn.lean:85–118` supplies the whole-argument worker/return topology. These frame/custody facts are distinct from physical alias facts.
- Passing the borrowed root as an ordinary transferable argument is separately subject to availability in candidate `Effects:238–241`. Its first-argument branch has the existing `ChildLoans.callWindows?` specialization; the new theorem is not a blanket theorem about every call or special window contract.

## Exact new theorem

Candidate `Check.borrowed_word_backing`, `Effects:261–269`, universally quantifies program p, procedure d, slot-state array s, root/child/other indices, index/value operands and a proposed outgoing edge pair. Its substantive premise is:

```lean
path : BorrowPath s root child
```

Its conclusion is exactly the conjunction that these three effect checks cannot return that successful edge pair:

```lean
Check.effect p d s (.store root index value) ≠ .ok edges
Check.effect p d s (.move root other) ≠ .ok edges
Check.effect p d s (.drop root) ≠ .ok edges
```

The proof takes `path.protects_root`, then splits the root occupancy check. If occupancy fails, the effect fails already; if it succeeds, `available` fails because the root has a loan. That matches the actual effect implementation: `available:70–71`, `need:78`, store at145, outbound move at94–95, and drop at109. The theorem adds a proposition about existing guards; it does not add a runtime check or change those effect branches.

Its premises do not say that the root's declared type is owner, that the child is a word span, or that s is a reachable well-typed state. The name describes the intended use; the proposition itself is a more general slot/loan admission fact. The inspected `BorrowPath` is a chain of explicit `.borrowed` edges, not a statement about arbitrary physical aliases or every alternative-origin loan shape.

The conclusion does not directly cover inbound move into root, every other mutation primitive, ordinary/foreign calls, provider hidden side effects, or native storage release. Some of those may have separate existing guards; they are not conclusions of this theorem. It also does not establish that a given host view actually has a `BorrowPath` to some independently supplied host argument.

## Physical and validation scope

The baseline distinction remains: public Reference HostInput keeps span words separate from byte regions, whereas the separate ByteRanges model converts word count to byte extent and permits overlap only for read/read. The new theorem is not a replacement for those physical loan premises or native/provider obligations. In particular, a readonly span overlapping mutable bytes is not made compatible by being a readonly capture or by occupying a distinct slot. DefraLens's native ABI review owns the existing entry guards and source carry.

No fixture results or performance conclusions were independently reviewed in this pass. No additional implementation, gate, repository edit or ref change is proposed.
