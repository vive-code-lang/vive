-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Rules
import Vive.Core.Reference.Provider.Simulation
import Vive.Core.Reference.Provider.LocalPath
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

/-- A reached typing point with a local control path. In particular,
    traversing a refusal edge of a local call needs a child return. -/
structure Visited (p : Checked) (root : String) (notes : Notes) (q : CheckedProc) (pc : Nat) : Prop where
  reached : Reached p root notes q pc
  path : Provider.LocalPath p q pc

/-- A call without a native implementation resolves to a body after
    specialization. A total fork in sequential execution either takes
    the launch edge or has the same destination on both edges. -/
structure Dispatch (p : Checked) (root : String) (notes : Notes) (policy : RunPolicy) : Prop where
  methods : ∀ {q pc name ts ids ws y n callee}, Visited p root notes q pc →
    q.code[pc]? = some (.step (.call name ts ids ws) y n) → p.findProc? name = some callee →
    callee.decl.nativeLeaf.isSome = false → body callee
  forks : ∀ {q pc y n}, Reached p root notes q pc → q.code[pc]? = some (.step .joinStart y n) →
    q.decl.body[pc]?.any (·.totalFork) → policy.admitParallel ∨ y = n

/-- The provider supplies the declared exit of a linked leaf with a
    refusal-free signature. No provider payload assumption enters control flow. -/
def PromisedExit : Provider.Supply := fun d _ ok _ => d.withoutRefusal #[] → ok

structure Position (p : Checked) (root : String) (n : Notes) (policy : RunPolicy)
    (q : CheckedProc) (input : Slots) (pc : Nat) (slots : Slots) : Prop extends Visited p root n q pc where
  visit : Analysis.Visit (CallFrame.Step n.plan q policy) input pc slots
  vacancy : VacantSuffix.Holds (context n q pc).vacancy slots

theorem begins (typed : WellTyped p root n) (reached : Reached p root n q 0) :
    let g := env p q.decl n.plan
    Fits g (entry g) (context n q 0).frame ∧ (context n q 0).vacancy = none := by
  obtain ⟨mem, impl, _⟩ := reachable_typed typed reached
  have proc := (typed.atProc q mem).2
  simp only [impl, if_true] at proc
  obtain ⟨s, known, fits, empty | empty⟩ := proc.2.1
  all_goals change n.point q.decl.name 0 = some s at known
  all_goals simpa [context, known, empty] using fits

theorem Position.enter (typed : WellTyped p root n) (reached : Reached p root n q 0) :
    Position p root n policy q input 0 input :=
  ⟨⟨reached, .entry⟩, .entry, by rw [(begins typed reached).2]; trivial⟩

theorem flows (typed : WellTyped p root n) (atPC : Reached p root n q pc)
    (fetch : q.code[pc]? = some ins) (edge : Next (env p q.decl n.plan) pc (context n q pc) ins dst t) :
    Fits (env p q.decl n.plan) t.frame (context n q dst).frame ∧
      ((context n q dst).vacancy = none ∨ (context n q dst).vacancy = t.vacancy) := by
  obtain ⟨_, _, _, read, _, _, transfer⟩ := site typed atPC
  cases Option.some.inj (fetch.symm.trans read)
  obtain ⟨_, target, known, fit⟩ := transfer _ _ edge
  change n.point q.decl.name dst = some target at known
  simpa [context, known] using fit

private theorem move (typed : WellTyped p root n) (atPC : Position p root n policy q input pc slots)
    (step : CallFrame.Step n.plan q policy pc slots dst after)
    (fetch : q.code[pc]? = some ins)
    (edge : Next (env p q.decl n.plan) pc (context n q pc) ins dst t)
    (path : Provider.LocalPath p q dst) (holds : VacantSuffix.Holds t.vacancy after) :
    Position p root n policy q input dst after := by
  refine ⟨⟨.next atPC.reached fetch edge, path⟩, atPC.visit.next step, ?_⟩
  rcases (flows typed atPC.reached fetch edge).2 with empty | same
  · rw [empty]; trivial
  · rw [same]; exact holds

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

theorem primitive_next (bound : Dispatch p root n policy)
    (atPC : Position p root n policy q input pc s) (fetch : q.code[pc]? = some (.step op y z))
    (ran : runOp policy s m op = .ok out) :
    let g := env p q.decl n.plan
    let c := context n q pc
    Next g pc c (.step op y z) (if out.ok then y else z) (advance g c op out.ok) := by
  have safe := primitive_outcome (quiet := (env p q.decl n.plan).withoutErr) ran
    (fun eq => bound.forks atPC.reached (eq ▸ fetch))
  cases ok : out.ok
  · rcases safe with pass | allowed | ⟨rfl, rfl⟩
    · rw [ok] at pass; contradiction
    · obtain ⟨_, transferred, _⟩ := VacantSuffix.run_effect (plan := n.plan) atPC.vacancy ran
      have possible : (VacantSuffix.effect (context n q pc).vacancy false op n.plan).isSome := by
        rw [← ok, transferred]; rfl
      rw [VacantSuffix.effect_possible] at possible
      exact .refusal (Bool.and_eq_true_iff.mpr ⟨allowed, possible⟩)
    · exact .success
  · exact .success

private theorem primitive (typed : WellTyped p root n) (bound : Dispatch p root n policy)
    (atPC : Position p root n policy q input pc s) (fetch : q.code[pc]? = some (.step op y z))
    (ran : runOp policy s m op = .ok out) :
    Position p root n policy q input (if out.ok then y else z) out.slots := by
  apply move typed atPC (.op fetch ran) fetch (primitive_next bound atPC fetch ran) (.op atPC.path fetch ran)
  obtain ⟨_, transferred, holds⟩ := VacantSuffix.run_effect (plan := n.plan) atPC.vacancy ran
  change VacantSuffix.Holds (VacantSuffix.effect _ _ _ n.plan).join _
  rw [transferred]; exact holds

theorem returns_promised {k : Nat} {ok : Bool} (impl : body callee) (ret : callee.code[k]? = some (.ret ok)) :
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

theorem call_next {ok : Bool} (found : p.findProc? name = some callee)
    (answer : callee.decl.fixedExit callee.code → ok) :
    let g := env p d plan
    let op := Op.call name ts args ws
    Next g pc s (.step op y z) (if ok then y else z) (advance g s op ok) := by
  cases ok
  · exact .refusal (call_refusal found answer)
  · exact .success

private theorem resume {ok : Bool} (typed : WellTyped p root n) (atPC : Position p root n policy q input pc s)
    (fetch : q.code[pc]? = some (.step (.call name ts args ws) y z))
    (found : p.findProc? name = some callee) (answer : callee.decl.fixedExit callee.code → ok)
    (path : Provider.LocalPath p q (if ok then y else z))
    (kept : ∀ i, CallFrame.keeps n.plan i ok (.call name ts args ws) → after[i]? = s[i]?) :
    Position p root n policy q input (if ok then y else z) after := by
  exact move typed atPC (.call fetch ok kept) fetch (call_next found answer) path (VacantSuffix.holds_frame atPC.vacancy kept)

private theorem source {p : Checked} (hit : p.procs.find? (·.decl.name == name) = some callee) :
    p.findProc? name = some callee := by rwa [Checked.findProc?_eq]

theorem leaf_promised (typed : WellTyped p root n) (mem : q ∈ p.procs) (leaf : q.decl.nativeLeaf = some impl)
    (reply : PromisedExit q.decl values ok returned) : q.decl.fixedExit q.code → ok := by
  intro fixed
  have empty := (typed.atProc _ mem).2
  simp only [body, leaf, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Array.isEmpty_iff] at empty
  rw [empty] at fixed
  exact reply (Bool.and_eq_true_iff.mp fixed).2

theorem simulation (typed : WellTyped p root n) (dispatch : Dispatch p root n policy) :
    Provider.Simulation p policy PromisedExit (Position p root n policy) where
  jump h fetch := move typed h (.jump fetch) fetch .jump (.jump h.path fetch) h.vacancy
  op h fetch ran := primitive typed dispatch h fetch ran
  preflight h fetch _ := move typed h (.call fetch false (fun _ _ => rfl)) fetch (.preflight (by simp))
    (.preflight h.path fetch) h.vacancy
  call h fetch prep found ordinary := by
    have impl := dispatch.methods h.toVisited fetch (source found) ordinary
    refine ⟨Position.enter typed (.call h.reached fetch (source found) impl), ?_⟩
    rintro ok result ⟨k, child, ret⟩
    exact resume typed h fetch (source found) (returns_promised impl ret)
      (.returned h.path fetch (source found) (by simpa using ordinary) child.path ret)
      (CallFrame.returned_frame typed.preservation prep found child.visit ret)
  foreign h fetch _ found leaf supply :=
    resume typed h fetch (source found) (leaf_promised typed (List.mem_of_find?_eq_some found) leaf supply)
      (.foreign h.path fetch (source found) leaf)
      (CallFrame.native_frame typed.preservation found leaf)

/-- The current instruction of every provider-extended execution prefix
    belongs to the typing's least interprocedural reachability closure.
    The vacancy asserted at this PC holds of the current sparse table.
    No shape or ownership condition on the initial slots is needed. -/
theorem prefix_position (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (lookup : p.findProc? root = some q) (promised : Provider.Supplies p oracle PromisedExit)
    (run : Provider.Prefix p policy oracle q args m host f stack mem state) :
    ∃ input, Position p root n policy f.proc input f.pc f.slots :=
  (simulation typed dispatch).prefix_ promised (Position.enter typed (.enter lookup)) run

/-- Return instructions are reached in the root activation itself. -/
theorem return_position (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (lookup : p.findProc? root = some q) (promised : Provider.Supplies p oracle PromisedExit)
    (run : Provider.Execution p policy oracle (Machine.frame q args) [] m host (.returned ok slots) mem state) :
    ∃ pc, Position p root n policy q (entrySlots q args) pc slots ∧ q.code[pc]? = some (.ret ok) :=
  (simulation typed dispatch).returned promised (Position.enter typed (.enter lookup)) run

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
