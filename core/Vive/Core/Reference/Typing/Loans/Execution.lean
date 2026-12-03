-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Calls
import Vive.Core.Reference.Provider.ABI

/-! Every live incoming reference, slice, span and byte descriptor in the
    active invocation has its entry value throughout sequential execution.
    The referent of a mutable byte window can change. The descriptor is
    restored to its caller when a borrowed child returns. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing

/-- A provider retains the descriptor of each incoming shared or
    exclusive loan and observes its declared refusal policy. -/
def Reply : Provider.Supply := fun d args ok slots =>
  PromisedExit d args ok slots ∧ (args.size = d.args.length → Same d args slots)

theorem staged (sig : Signature (env p d plan)) (promise : PromisedExit d args ok (Provider.commit d args values ok)) :
    Reply d args ok (Provider.commit d args values ok) := by
  refine ⟨promise,?_⟩
  rintro arity i ⟨s,hit,live,loan⟩
  have yes := (borrowed_formal (ok := ok) sig hit (loan_borrowed loan)).2 live
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  have same := Provider.commit_at (ok := ok) (inputs := args) (staged := values) hit
  have lhs : i < (Provider.commit d args values ok).size := by simpa [Provider.commit]
  have rhs : i < args.size := arity.symm ▸ inside
  simp only [getElem!_pos (Provider.commit d args values ok) i lhs,getElem!_pos args i rhs,yes,live,if_true] at same
  rw [getElem?_pos (Provider.commit d args values ok) i lhs,getElem?_pos args i rhs,same]

def Kept (d : Proc) (start : Slots) (f : Frame) (s : Slots) :=
  ∀ i, Original d i → f[i]? = some .live ∧ s[i]? = start[i]?

theorem Kept.same (h : Kept d start f s) : Same d start s := fun i old => (h i old).2

theorem Kept.weaken (h : Kept q.decl start f s) (typed : WellTyped p root n) (hit : q ∈ p.procs)
    (fit : Fits (env p q.decl n.plan) f after) : Kept q.decl start after s :=
  fun i old => ⟨(input typed hit old).weaken (h i old).1 fit,(h i old).2⟩

def Tracked (p : Checked) (root : String) (n : Notes) (policy : RunPolicy) (q : CheckedProc) (start : Slots) (pc : Nat) (s : Slots) :=
  Position p root n policy q start pc s ∧ Kept q.decl start (context n q pc).frame s

theorem Tracked.entry {initial : Slots} (typed : WellTyped p root n) (start : Position p root n policy q initial 0 initial) :
    Tracked p root n policy q initial 0 initial := by
  have hit := (reachable_typed typed start.reached).1
  have kept : Kept q.decl initial (Typing.entry (env p q.decl n.plan)) initial :=
    fun _ old => ⟨(input typed hit old).entry,rfl⟩
  exact ⟨start,kept.weaken typed hit (begins typed start.reached).1⟩

private theorem Tracked.resume {ok : Bool} (h : Tracked p root n policy q start pc s)
    (typed : WellTyped p root n) (concrete : Instantiated p root n)
    (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (args,parents)))
    (found : p.procs.find? (·.decl.name == name) = some target)
    (promise : target.decl.fixedExit target.code → ok)
    (retained : args.size = target.decl.args.length → Same target.decl args slots) :
    Kept q.decl start (context n q (if ok then y else z)).frame
      (restoreArgs (moveArgs s xs) xs (restoreParents parents slots)) := by
  cases concrete h.1.toVisited fetch
  obtain ⟨callee,app,read⟩ := call_operands typed h.1.reached fetch found
  have sig := (typed.atProc target (List.mem_of_find?_eq_some found)).1.1
  have lookup := found
  rw [← Checked.findProc?_eq] at lookup
  have kept := retained ((prepare_size prep).trans app.2.1)
  have hit := (reachable_typed typed h.1.reached).1
  refine Kept.weaken ?_ typed hit (flows typed h.1.reached fetch (call_next lookup promise)).1
  intro i old
  obtain ⟨live,eq⟩ := h.2 i old
  have loan := (input typed hit old).kind
  exact ⟨logical_call sig app callee read loan live, (physical_call app callee read loan live prep kept).trans eq⟩

theorem tracking (typed : WellTyped p root n) (dispatch : Dispatch p root n) (concrete : Instantiated p root n) :
    Provider.Simulation p policy Reply (Tracked p root n policy) where
  jump h fetch :=
    ⟨(simulation typed dispatch).jump h.1 fetch,
     h.2.weaken typed (reachable_typed typed h.1.reached).1 (flows typed h.1.reached fetch .jump).1⟩
  preflight h fetch no :=
    ⟨(simulation typed dispatch).preflight h.1 fetch no,
     h.2.weaken typed (reachable_typed typed h.1.reached).1 (flows typed h.1.reached fetch (.preflight (by simp))).1⟩
  op h fetch ran := by
    have hit := (reachable_typed typed h.1.reached).1
    have fit := (flows typed h.1.reached fetch (primitive_next h.1 fetch ran)).1
    obtain ⟨types,reads⟩ := local_operands typed h.1.reached fetch
    refine ⟨(simulation typed dispatch).op h.1 fetch ran,Kept.weaken ?_ typed hit fit⟩
    intro i old
    obtain ⟨live,eq⟩ := h.2 i old
    obtain ⟨ctx,kept⟩ := (input typed hit old).primitive (typed.atProc _ hit).1.1 typed.fields live types reads ran
    exact ⟨ctx,kept.trans eq⟩
  call h fetch prep found ordinary := by
    obtain ⟨child,restore⟩ := (simulation typed dispatch).call h.1 fetch prep found ordinary
    refine ⟨.entry typed child,?_⟩
    rintro ok s ⟨pc,done,exit_⟩
    have body_ := (reachable_typed typed done.1.reached).2.1
    exact ⟨restore ok s ⟨pc,done.1,exit_⟩,
      h.resume typed concrete fetch prep found (returns_promised body_ exit_) done.2.same.entry⟩
  foreign h fetch prep found native receipt :=
    ⟨(simulation typed dispatch).foreign h.1 fetch prep found native receipt.1,
     h.resume typed concrete fetch prep found (leaf_promised typed (List.mem_of_find?_eq_some found) native receipt.1) receipt.2⟩

theorem atPrefix (typed : WellTyped p root n) (dispatch : Dispatch p root n) (concrete : Instantiated p root n)
    (lookup : p.findProc? root = some q) (given : Provider.Supplies p oracle Reply)
    (run : Provider.Prefix p policy oracle q args m host f ks mem state) :
    ∃ start, Tracked p root n policy f.proc start f.pc f.slots :=
  (tracking typed dispatch concrete).prefix_ given (.entry typed (.enter typed (.enter lookup))) run

/-- At every prefix in the invoked frame the descriptors have exactly
    the input values supplied to that invocation. -/
theorem atRoot (typed : WellTyped p root n) (dispatch : Dispatch p root n) (concrete : Instantiated p root n)
    (start : Reached p root n q 0) (given : Provider.Supplies p oracle Reply) (arity : args.size = q.decl.args.length)
    (run : Provider.Prefix p policy oracle q args m host f [] mem state) :
    f.proc = q ∧ Same q.decl args f.slots := by
  obtain ⟨proc,h⟩ := (tracking typed dispatch concrete).atRoot given (.entry typed (.enter typed start)) run
  exact ⟨proc,h.2.same.entry arity⟩

/-- On an ordinary return, the live loans of the original caller are
    exactly the incoming descriptors, on either control-flow edge. -/
theorem returned (typed : WellTyped p root n) (dispatch : Dispatch p root n) (concrete : Instantiated p root n)
    (start : Reached p root n q 0) (given : Provider.Supplies p oracle Reply)
    (arity : args.size = q.decl.args.length)
    (run : Provider.Execution p policy oracle (Machine.frame q args) [] m host (.returned ok slots) mem state) :
    Same q.decl args slots := by
  obtain ⟨_,h,_⟩ := (tracking typed dispatch concrete).returned given (.entry typed (.enter typed start)) run
  exact h.2.same.entry arity

end Vive.Core.Reference.Typed.Loans
