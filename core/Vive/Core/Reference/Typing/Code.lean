-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.ScalarEntry
import Vive.Core.KeyLower.Provenance
import Vive.Core.Check.Capabilities
import Vive.Core.Typing.Anchors

/-! Resolve the static instruction-set conditions of the ordinary
    interpreter. Source reuse retains concrete headers and excludes
    structural key requests. Procedure admission supplies the method
    arity rule, and the caller's typing identifies the named target. -/
namespace Vive.Core.Reference.Typed
open Typing

def Monomorphic (p : Checked) := ∀ q ∈ p.procs, q.decl.params = []

def MethodArity (p : Checked) :=
  ∀ q ∈ p.procs, q.decl.nativeLeaf = none → q.decl.isMethod → q.decl.params.isEmpty = false

def NoKeys (p : Checked) := ∀ q ∈ p.procs, KeyLower.Keyless q

def Unscheduled (p : Checked) := p.procs.any Capabilities.usesSchedule = false

structure Lowered (p : Checked) : Prop where
  mono : Monomorphic p
  methods : MethodArity p
  keys : NoKeys p

theorem MethodArity.checked (done : check program = .ok p) : MethodArity p :=
  fun _ hit => check_method_parameter done hit

theorem MethodArity.specialized (done : lowerKeys source name = .ok p) : MethodArity p :=
  fun _ hit => lowerKeys_method_parameter done hit

theorem Lowered.reuse (methods : MethodArity p) (made : KeyLower.sourceGraph? p all = .ok (some graph)) :
    Lowered graph := by
  obtain ⟨_, _, member⟩ := KeyLower.sourceGraph_workers made
  exact ⟨fun q hit => KeyLower.reusable_parameters (member q hit).2,
    fun q hit => methods q (member q hit).1, fun q hit => KeyLower.reusable_keys (member q hit).2⟩

theorem MethodArity.selected (methods : MethodArity p) (made : Checked.reachableNamed p name = .ok (graph,names)) :
    MethodArity graph := by
  obtain ⟨_,_,reuse | ⟨_,_,_,_,checked,scope⟩⟩ := KeyLower.reachableNamed_origin made
  · exact (Lowered.reuse methods reuse).methods
  · exact fun _ member => scope.method_parameter checked member

private theorem found {p : Checked} (site : p.findProc? name = some q) : q ∈ p.procs :=
  List.mem_of_find?_eq_some (by simpa only [Checked.findProc?_eq] using site)

private theorem call_arity (typed : WellTyped p root n) (atPC : Reached p root n q pc)
    (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z)) :
    ∃ target, p.findProc? name = some target ∧ ts.length = target.decl.params.length := by
  obtain ⟨decl, chosen, app⟩ := (local_operands typed atPC fetch).1.1
  obtain ⟨worker, selected, rfl⟩ := Option.map_eq_some.mp chosen
  exact ⟨worker, selected, app.1⟩

theorem Monomorphic.instantiated (mono : Monomorphic p) (typed : WellTyped p root n) : Instantiated p root n := by
  intro q pc name ts xs ws y z reach fetch
  obtain ⟨target, hit, arity⟩ := call_arity typed reach.reached fetch
  rw [mono _ (found hit)] at arity
  exact List.eq_nil_of_length_eq_zero arity

theorem MethodArity.dispatch (methods : MethodArity p) (typed : WellTyped p root n) (concrete : Instantiated p root n) :
    Dispatch p root n := by
  constructor
  · intro q pc name ts xs ws y z target reach fetch lookup ordinary
    obtain ⟨q, found_, length⟩ := call_arity typed reach.reached fetch
    cases Option.some.inj (lookup.symm.trans found_)
    rw [concrete reach fetch] at length
    have nil := List.eq_nil_of_length_eq_zero length.symm
    have local_ : target.decl.nativeLeaf = none := by simpa using ordinary
    cases method : target.decl.isMethod
    · simp [body, local_, method]
    · have used := methods _ (found lookup) local_ method
      simp [nil] at used

theorem Lowered.dispatch (h : Lowered p) (typed : WellTyped p root n) :
    Dispatch p root n := h.methods.dispatch typed (h.mono.instantiated typed)

private theorem closed_slot (sig : Signature g) (plain : g.caller.params = []) (i : Nat) :
    (g.ty i matches .var _) = false := by
  by_cases bound : i < g.slots.size
  · have valid := (sig.declared bound).1
    cases t : g.ty i <;> try rfl
    rw [t, plain] at valid
    cases valid; contradiction
  simp only [Env.ty, Env.slot, getElem?_neg g.slots i bound, Option.getD_none]

def ClosedScalar : Op → Prop
  | .openScalar .. => False
  | _ => True

theorem Monomorphic.closed_scalar (mono : Monomorphic p) (typed : WellTyped p root n)
    (atPC : Reached p root n q pc) (site : q.code[pc]? = some (.step op y z)) :
    ClosedScalar op := by
  cases op <;> try trivial
  have member := (Typing.reachable_typed typed atPC).1
  have closed := closed_slot (typed.atProc _ member).1.1 (mono q member)
  have opened := (local_operands typed atPC site).1.1.1
  rcases opened with h | h
  · cases (closed _).symm.trans h
  obtain ⟨i,_,open_ty⟩ := List.any_eq_true.mp h
  cases (closed i).symm.trans open_ty

theorem unscheduled_op {pc : Nat} (ordinary : Unscheduled p) (member : q ∈ p.procs)
    (site : q.code[pc]? = some (.step op y z)) (prepared : KeyLower.keyOperand? (.step op y z) = none)
    (closed : ClosedScalar op) :
    machineOp op := by
  have unscheduled := List.any_eq_false.mp ordinary q member
  have none_ := Bool.eq_false_iff.mpr unscheduled
  simp only [Capabilities.usesSchedule, Bool.or_eq_false_iff] at none_
  obtain ⟨bound, eq⟩ := Array.getElem?_eq_some_iff.mp site
  have direct_ := Array.any_eq_false.mp none_.2 pc bound
  rw [eq] at direct_
  cases op <;> first | rfl | contradiction

theorem Lowered.sequential (code : Lowered p) (ordinary : Unscheduled p) (typed : WellTyped p root n) :
    Sequential p root n := by
  intro q pc op y z reach site
  have member := (Typing.reachable_typed typed reach.reached).1
  exact unscheduled_op ordinary member site (code.keys q member pc _ site)
    (code.mono.closed_scalar typed reach.reached site)

private theorem fallback {p : Checked} (member : q ∈ p.declineAssembly.procs) :
    ∃ a ∈ p.procs, q = a ∨ (q.decl.params = a.decl.params ∧ q.code = #[.ret false]) := by
  obtain ⟨a, hit, def_⟩ := List.mem_map.mp member
  refine ⟨a, hit, ?_⟩
  unfold CheckedProc.declineAssembly at def_
  split at def_ <;> cases def_
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl rfl

theorem Monomorphic.decline (headers : Monomorphic p) : Monomorphic p.declineAssembly := by
  intro q hit
  obtain ⟨_, member, rfl | ⟨params, _⟩⟩ := fallback hit
  · exact headers _ member
  · exact params.trans (headers _ member)

theorem NoKeys.decline (keys : NoKeys p) : NoKeys p.declineAssembly := by
  intro q hit
  obtain ⟨_, member, rfl | ⟨_, code⟩⟩ := fallback hit
  · exact keys _ member
  · intro i ins found
    rw [code] at found
    have only := Array.mem_of_getElem? found
    simp at only
    rw [only]
    rfl

theorem MethodArity.decline (headers : MethodArity p) (typed : WellTyped p.declineAssembly root n) :
    MethodArity p.declineAssembly := by
  intro q hit leaf method
  obtain ⟨_, member, rfl | ⟨_, code⟩⟩ := fallback hit
  · exact headers _ member leaf method
  · have shape := (typed.atProc q hit).2
    simp [body, method, code] at shape

theorem Lowered.decline (h : Lowered p) (typed : WellTyped p.declineAssembly root n) : Lowered p.declineAssembly :=
  ⟨h.mono.decline, h.methods.decline typed, h.keys.decline⟩

end Vive.Core.Reference.Typed
