-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Rules
import Vive.Core.Reference.Provider.Simulation
import Vive.Core.Reference.Provider.Environment
import Vive.Core.Reference.Refusal
import Vive.Core.VacantSuffixProof

/-! Control flow of the actual sequential reference interpreter. The
    typing omits impossible refusal edges for literal sparse writes and
    calls. We follow the instruction that ran and use the callee's
    return instruction, including for recursive calls. -/
namespace Vive.Core.Reference.Typed
open Typing

/-- The empty default is used only before evidence of reachability.
    A reached PC always has the point specified by the typing. -/
def context (n : Notes) (q : CheckedProc) (pc : Nat) := (n.point q.decl.name pc).getD default

theorem site (typed : WellTyped p root n) (atPC : Reached p root n q pc) :
    n.point q.decl.name pc = some (context n q pc) ∧ Site (env p q.decl n.plan) n q pc (context n q pc) := by
  obtain ⟨_, _, _, s, known, valid⟩ := reachable_typed typed atPC
  simpa [context, known] using valid

/-- A call without a native implementation resolves to a body after
    specialization. A total fork in sequential execution either takes
    the launch edge or has the same destination on both edges. -/
structure Dispatch (p : Checked) (root : String) (notes : Notes) (policy : RunPolicy) : Prop where
  methods : ∀ {q pc name ts ids ws y n callee}, Reached p root notes q pc →
    q.code[pc]? = some (.step (.call name ts ids ws) y n) → p.findProc? name = some callee →
    callee.decl.nativeLeaf.isSome = false → body callee
  forks : ∀ {q pc y n}, Reached p root notes q pc → q.code[pc]? = some (.step .joinStart y n) →
    q.decl.body[pc]?.any (·.totalFork) → policy.admitParallel ∨ y = n

/-- The provider supplies the declared exit of a linked leaf with a
    refusal-free signature. No provider payload assumption enters control flow. -/
def PromisedExit : Provider.Supply := fun d _ ok _ => d.withoutRefusal #[] → ok

structure Position (p : Checked) (root : String) (n : Notes) (policy : RunPolicy)
    (q : CheckedProc) (input : Slots) (pc : Nat) (slots : Slots) : Prop where
  reached : Reached p root n q pc
  visit : Analysis.Visit (CallFrame.Step n.plan q policy) input pc slots
  vacancy : VacantSuffix.Holds (context n q pc).vacancy slots

private theorem enter (typed : WellTyped p root n) (reached : Reached p root n q 0) :
    Position p root n policy q input 0 input := by
  obtain ⟨mem, impl, _⟩ := reachable_typed typed reached
  have proc := (typed.atProc q mem).2
  simp only [impl, if_true] at proc
  obtain ⟨s, known, _, empty | empty⟩ := proc.2.1
  all_goals change n.point q.decl.name 0 = some s at known
  all_goals exact ⟨reached, .entry, by simp [context, known, empty, VacantSuffix.Holds]⟩

private theorem move (typed : WellTyped p root n) (atPC : Position p root n policy q input pc slots)
    (step : CallFrame.Step n.plan q policy pc slots dst after)
    (fetch : q.code[pc]? = some ins)
    (edge : Next (env p q.decl n.plan) pc (context n q pc) ins dst t)
    (holds : VacantSuffix.Holds t.vacancy after) :
    Position p root n policy q input dst after := by
  refine ⟨.next atPC.reached fetch edge, atPC.visit.next step, ?_⟩
  obtain ⟨_, _, _, read, _, _, transfer⟩ := site typed atPC.reached
  cases Option.some.inj (fetch.symm.trans read)
  obtain ⟨_, target, known, _, empty | same⟩ := transfer _ _ edge
  all_goals change n.point q.decl.name dst = some target at known
  · simp [context, known, empty, VacantSuffix.Holds]
  · simpa [context, known, same] using holds

private theorem primitive_outcome (ran : runOp policy slots mem op = .ok out)
    (fork : op = .joinStart → (q : CheckedProc).decl.body[pc]?.any (·.totalFork) → policy.admitParallel ∨ y = z) :
    out.ok ∨ q.decl.mayRefuse quiet pc op ∨ (op = .joinStart ∧ y = z) := by
  rcases runOp_outcome ran with h | h
  · exact .inl h
  unfold Proc.mayRefuse
  split
  · cases total : q.decl.body[pc]?.any (·.totalFork)
    · exact .inr (.inl rfl)
    · rcases fork rfl total with go | same
      · cases ran
        exact .inl go
      · exact .inr (.inr ⟨rfl, same⟩)
  · cases ran
  · exact .inr (.inl h)

private theorem primitive (typed : WellTyped p root n) (bound : Dispatch p root n policy)
    (atPC : Position p root n policy q input pc s) (fetch : q.code[pc]? = some (.step op y z))
    (ran : runOp policy s m op = .ok out) :
    Position p root n policy q input (if out.ok then y else z) out.slots := by
  have real : CallFrame.Step n.plan q policy _ _ _ _ := .op fetch ran
  have safe := primitive_outcome (quiet := (env p q.decl n.plan).withoutErr) ran
    (fun eq => bound.forks atPC.reached (eq ▸ fetch))
  obtain ⟨g, transferred, holds⟩ := VacantSuffix.run_effect (plan := n.plan) atPC.vacancy ran
  have post : VacantSuffix.Holds (advance (env p q.decl n.plan) (context n q pc) op out.ok).vacancy out.slots := by
    change VacantSuffix.Holds (VacantSuffix.effect _ _ _ n.plan).join _
    rw [transferred]
    exact holds
  cases ok : out.ok <;> simp only [ok, Bool.false_eq_true, ↓reduceIte] at real post ⊢
  · rcases safe with pass | allowed | ⟨rfl, rfl⟩
    · rw [ok] at pass; contradiction
    · have possible : (VacantSuffix.effect (context n q pc).vacancy false op n.plan).isSome := by
        rw [← ok, transferred]; rfl
      rw [VacantSuffix.effect_possible] at possible
      exact move typed atPC real fetch (.refusal (Bool.and_eq_true_iff.mpr ⟨allowed, possible⟩)) post
    · cases ran
      exact move typed atPC real fetch .success (VacantSuffix.holds_frame atPC.vacancy (fun _ _ => rfl))
  · exact move typed atPC real fetch .success post


private theorem returned {k : Nat} {ok : Bool} (impl : body callee) (ret : callee.code[k]? = some (.ret ok)) :
    callee.decl.fixedExit callee.code → ok := by
  intro fixed
  have localBody : callee.decl.nativeLeaf = none :=
    Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp impl).1
  simp [Proc.fixedExit, Proc.withoutRefusal, localBody] at fixed
  obtain ⟨bound, ins⟩ := Array.getElem?_eq_some_iff.mp ret
  have only := fixed.2.2 k bound
  rw [ins] at only
  cases ok <;> first | contradiction | rfl

private theorem call_refusal (found : p.findProc? name = some callee)
    (refused : callee.decl.fixedExit callee.code → false = true) :
    refuses (env p d plan) pc s (.call name ts args ws) := by
  have unused : VacantSuffix.put? s.vacancy (.call name ts args ws) = none := by cases s.vacancy <;> rfl
  rw [refuses, unused]
  cases ws with
  | cons _ _ => rfl
  | nil =>
    have fixed : callee.decl.fixedExit callee.code = false := Bool.eq_false_iff.mpr fun h => Bool.noConfusion (refused h)
    simp only [Proc.mayRefuse, env, found, Option.any_some, fixed, Bool.false_and, Bool.not_false]
    rfl

private theorem resume {ok : Bool} (typed : WellTyped p root n) (atPC : Position p root n policy q input pc s)
    (fetch : q.code[pc]? = some (.step (.call name ts args ws) y z))
    (found : p.findProc? name = some callee) (answer : callee.decl.fixedExit callee.code → ok)
    (kept : ∀ i, CallFrame.keeps n.plan i ok (.call name ts args ws) → after[i]? = s[i]?) :
    Position p root n policy q input (if ok then y else z) after := by
  have post := VacantSuffix.holds_frame atPC.vacancy kept
  cases ok with
  | false => exact move typed atPC (.call fetch false kept) fetch (.refusal (call_refusal found answer)) post
  | true => exact move typed atPC (.call fetch true kept) fetch .success post

private theorem source {p : Checked} (hit : p.procs.find? (·.decl.name == name) = some callee) :
    p.findProc? name = some callee := by rwa [Checked.findProc?_eq]

theorem simulation (typed : WellTyped p root n) (dispatch : Dispatch p root n policy) :
    Provider.Simulation p policy PromisedExit (Position p root n policy) where
  jump h fetch := move typed h (.jump fetch) fetch .jump h.vacancy
  op h fetch ran := primitive typed dispatch h fetch ran
  preflight h fetch _ := move typed h (.call fetch false (fun _ _ => rfl)) fetch (.preflight (by simp)) h.vacancy
  call h fetch prep found ordinary := by
    have impl := dispatch.methods h.reached fetch (source found) ordinary
    refine ⟨enter typed (.call h.reached fetch (source found) impl), ?_⟩
    rintro ok result ⟨k, child, ret⟩
    exact resume typed h fetch (source found) (returned impl ret)
      (CallFrame.returned_frame typed.preservation prep found child.visit ret)
  foreign h fetch _ found leaf supply := by
    have valid := (typed.atProc _ (List.mem_of_find?_eq_some found)).2
    have empty : _ := valid
    simp only [body, leaf, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Array.isEmpty_iff] at empty
    refine resume typed h fetch (source found) (fun fixed => supply ?_) (CallFrame.native_frame typed.preservation found leaf)
    rw [empty] at fixed
    exact (Bool.and_eq_true_iff.mp fixed).2


/-- The current instruction of every provider-extended execution prefix
    belongs to the typing's least interprocedural reachability closure.
    The vacancy asserted at this PC holds of the current sparse table.
    No shape or ownership condition on the initial slots is needed. -/
theorem prefix_position (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (lookup : p.findProc? root = some q) (promised : Provider.Supplies p oracle PromisedExit)
    (run : Provider.Prefix p policy oracle q args m host f stack mem state) :
    ∃ input, Position p root n policy f.proc input f.pc f.slots :=
  (simulation typed dispatch).prefix_ promised (enter typed (.enter lookup)) run

/-- Return instructions are reached in the root activation itself. -/
theorem return_position (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (lookup : p.findProc? root = some q) (promised : Provider.Supplies p oracle PromisedExit)
    (run : Provider.Execution p policy oracle (Machine.frame q args) [] m host (.returned ok slots) mem state) :
    ∃ pc, Position p root n policy q (entrySlots q args) pc slots ∧ q.code[pc]? = some (.ret ok) :=
  (simulation typed dispatch).returned promised (enter typed (.enter lookup)) run

theorem reachable_position (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (lookup : p.findProc? root = some q) (run : Reachable p policy q args m proc pc slots) :
    ∃ input, Position p root n policy proc input pc slots := by
  obtain ⟨_, _, observed⟩ := Provider.Prefix.of_reachable (oracle := Provider.closed) (host := ()) run
  exact prefix_position typed dispatch lookup (Provider.closed_supplies _ _) observed

theorem exec_position (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (lookup : p.findProc? root = some q)
    (run : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (.returned ok slots, mem)) :
    ∃ pc, Position p root n policy q (entrySlots q args) pc slots ∧ q.code[pc]? = some (.ret ok) :=
  return_position typed dispatch lookup (Provider.closed_supplies _ _) (Provider.Execution.of_exec (host := ()) run)

end Vive.Core.Reference.Typed
