-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Frame
import Vive.Core.IR.PositionViews
import Vive.Core.Typing.Permissions
import Vive.Core.Typing.Aliases
import Vive.Core.CallEffects.Faults
import Vive.Core.VacantSuffix
import Vive.Core.Typing.Grants

/-! Judgments for explicitly annotated Core. Local edges compare the
    declaration, the incoming context and the continuation chosen by each
    possible outcome. Cycles use the same rule as any other edge. -/
namespace Vive.Core.Typing
open Analysis (indexedMembers decideMembers)

attribute [local instance] equalFrame

structure Point where
  frame : Frame
  vacancy : Option VacantSuffix.Fact := none
  deriving Inhabited, DecidableEq

structure Notes where
  plan : CallFrame.Plan := {}
  frames : Std.HashMap String (Array (Option Point)) := {}
  faulty : Std.HashSet String := {}
  permissions : Permissions := {}
  shared : Shared := {}
  grants : Std.HashMap String Grants := {}
  deriving Inhabited

def Notes.point (notes : Notes) (name : String) (pc : Nat) :=
  (notes.frames[name]?.bind (·[pc]?)).join

def Notes.active (notes : Notes) (name : String) (pc : Nat) :=
  (notes.point name pc).isSome

def body (q : CheckedProc) := q.decl.nativeLeaf.isNone && !q.decl.isMethod

private def anchor (g : Env) (root : String) (ty : Ty) :=
  (g.caller.slots.find? (·.name == root)).any fun s => s.ty == ty.anchorView

def RootsMatch (g : Env) (s : Slot) : Prop :=
  match s.ty.scopedRoots? g.records with
  | some (.pair a b) => Found s.productRoots? fun ns => anchor g ns.1 a ∧ anchor g ns.2 b
  | some (.single t) => Found s.exactRoot? fun n => anchor g n t
  | none => s.origins.isSome → s.ty.isLoan ∧ !s.live ∧ s.productRoots?.isNone ∧
      (((s.name ∈ g.caller.yes ∨ s.name ∈ g.caller.no) ∧
        ∀ n ∈ s.roots, Found (g.caller.args.find? (·.name == n)) fun parent =>
          s.ty.acceptsLoanOrigin parent.ty ∨ g.caller.regionLender g.record s parent) ∨
       s.localWindow g.caller.args g.caller.locals)

private theorem formal_iff (d : Proc) (n : String) :
    (PositionViews.direct d).formal n ↔ n ∈ d.args.map (·.name) := by
  simp [PositionViews.direct,List.any_eq_true]

private theorem retained_iff (d : Proc) (n : String) :
    (PositionViews.direct d).retained n ↔
      ∃ t ∈ d.args, t.name = n ∧ t.live ∧ n ∈ d.yes ∧ n ∈ d.no := by
  simp [PositionViews.direct,PositionViews.retained,List.any_eq_true,← and_assoc]

-- Formals precede locals, so the first matching slot of a formal name
-- is its first argument even before duplicate names have been rejected.
private def lender (views : PositionViews) (n : String) :=
  if views.formal n then views.slot n else none

private theorem lender_eq (d : Proc) (n : String) :
    d.args.find? (·.name == n) = lender (PositionViews.direct d) n := by
  simp only [lender,PositionViews.direct,Proc.slots,List.find?_append]
  simp only [List.any_eq_true,← List.find?_isSome]
  cases d.args.find? (·.name == n) <;> rfl

private def decideRoots (g : Env) (views : PositionViews) (exact_ : views = PositionViews.direct g.caller)
    (s : Slot) : Decidable (RootsMatch g s) := by
  have slot (n) : g.caller.slots.find? (·.name == n) = views.slot n := by rw [exact_]; rfl
  have arg (n) : g.caller.args.find? (·.name == n) = lender views n := by rw [exact_,lender_eq]
  letI := decideMembers (keys := g.caller.yes) ⟨views.yes,by rw [exact_]; rfl⟩
  letI := decideMembers (keys := g.caller.no) ⟨views.no,by rw [exact_]; rfl⟩
  unfold RootsMatch anchor
  simp only [slot,arg]
  split <;> infer_instance

instance : Decidable (RootsMatch g s) := decideRoots g (.direct g.caller) rfl s

def Signature (g : Env) : Prop :=
  let d := g.caller
  let args := d.args.map (·.name)
  d.params.Nodup ∧ (g.slots.toList.map (·.name)).Nodup ∧
  (d.keyParams ++ d.orderParams).Nodup ∧ (∀ n ∈ d.keyParams ++ d.orderParams, n ∈ d.params) ∧
  d.yes.Nodup ∧ d.no.Nodup ∧ (∀ name ∈ d.yes ++ d.no, name ∈ args) ∧
  ∀ a ∈ g.slots.toList.zipIdx, let s := a.1
    SlotType g.records d.params s.ty ∧ RootsMatch g s ∧
    (∀ parent ∈ s.placeHome.toList, parent.1 < a.2 ∧
      g.project parent.1 ⟨false,[parent.2]⟩ == some s.ty) ∧
    if a.2 < d.args.length then
      (s.ty.isBorrowed ∧ s.origins.isNone → s.live ∧ s.name ∈ d.yes ∧ s.name ∈ d.no) ∧
      ∀ root ∈ s.roots, ∃ t ∈ d.args, t.name = root ∧ t.live ∧ root ∈ d.yes ∧ root ∈ d.no
    else (s.byteSource.isSome = s.live ∧ (∀ src ∈ s.byteSource.toList, src.admitted d.args ∧ s.ty.isByteView))

attribute [local instance] decideDistinct

instance : Decidable (Signature g) := by
  unfold Signature
  dsimp only
  generalize g.caller.args.length = arity
  let views := PositionViews.prepare g.caller g.caller.slotCount
  letI := decideMembers (keys := g.caller.yes) ⟨views.yes,rfl⟩
  letI := decideMembers (keys := g.caller.no) ⟨views.no,rfl⟩
  letI : DecidablePred (· ∈ g.caller.args.map (fun s : Slot => s.name)) := fun name =>
    decidable_of_iff (views.formal name) (formal_iff g.caller name)
  letI : DecidablePred (fun n => ∃ t ∈ g.caller.args, t.name = n ∧ t.live ∧ n ∈ g.caller.yes ∧ n ∈ g.caller.no) :=
    fun n => decidable_of_iff (views.retained n) (retained_iff g.caller n)
  letI : DecidablePred (RootsMatch g) := decideRoots g views rfl
  repeat' first | refine @decideIndexed _ g.slots _ ?_ | refine @instDecidableAnd _ _ inferInstance ?_
  intro pair
  dsimp only
  split <;> infer_instance

def Boundary (g : Env) (notes : Notes) : Prop :=
  Signature g ∧ (∀ use ∈ declaredUses g, use ∈ notes.permissions) ∧
  (∀ i ∈ g.caller.requiredReadOnly, Found g.caller.args[i]? fun s =>
    s.live ∧ (s.ty.isScalar → (g.caller.name,i) ∈ notes.shared)) ∧
  (g.caller.nativeFault → g.caller.name ∈ notes.faulty) ∧
  ∀ cb ∈ g.caller.callback.toList, Found (g.callee cb.1) fun target =>
    cb.2.length = target.params.length ∧ (cb.1 ∈ notes.faulty → g.caller.name ∈ notes.faulty)

instance : Decidable (Boundary g n) := by unfold Boundary; infer_instance

def needs (g : Env) (notes : Notes) (q : CheckedProc) (pc : Nat) (ins : Instr) : List Permit :=
  let localUses := match ins with
    | .step .joinStart .. => captures g q pc
    | .step op .. => usedBy g op
    | _ => []
  match ins.faultArgsWith (fun name _ => notes.faulty.contains name) with
  | none => localUses
  | some passed => localUses ++ (q.unwindAt pc).filterMap fun i =>
      if passed.contains i then none else some (.dispose,g.ty i)

def Permitted (g : Env) (notes : Notes) (q : CheckedProc) (pc : Nat) (ins : Instr) : Prop :=
  (∀ key ∈ repeated ins, key ∈ notes.shared) ∧
  ((ins.faultArgsWith (fun n _ => notes.faulty.contains n)).isSome → q.decl.name ∈ notes.faulty) ∧
    ∀ duty ∈ needs g notes q pc ins, duty ∈ notes.permissions

instance : Decidable (Permitted g n q pc ins) := by unfold Permitted; infer_instance

def Flows (g : Env) (notes : Notes) (pc : Nat) (incoming : Point) : Prop :=
  Found (notes.point g.caller.name pc) fun atPC =>
    Fits g incoming.frame atPC.frame ∧ (atPC.vacancy = none ∨ atPC.vacancy = incoming.vacancy)

instance : Decidable (Flows g notes pc s) := by unfold Flows; infer_instance

/-- A reachable context must agree with both masks carried by the actual
    instruction, including partitioned resources on exceptional unwind. -/
def Recorded (g : Env) (q : CheckedProc) (pc : Nat) (s : Point) : Prop :=
  q.occupancy[pc]?.isSome ∧ s.frame.size = g.slots.size ∧
  (q.unwindAt pc).Nodup ∧ (∀ i ∈ q.unwindAt pc, i < s.frame.size) ∧
  ∀ item ∈ s.frame.toList.zipIdx, let (held,i) := item
    (∀ parent ∈ held.parents, parent < s.frame.size) ∧
    q.occupiedAt pc i = occupied held ∧
    (i ∈ q.unwindAt pc ↔ (g.ty i).owns ∧ (occupied held ∨ (held matches .partitioned _ true)))

/-- Check fixed parent indices without allocating singleton or pair lists. -/
private def decideParents (n : Nat) (held : SlotState) :
    Decidable (∀ parent ∈ held.parents, parent < n) := by
  cases held
  case' loan roots => cases roots
  all_goals
    simp only [SlotState.parents,LoanOrigin.roots,List.forall_mem_cons,
      List.not_mem_nil,false_implies,implies_true,and_true]
    infer_instance

instance : Decidable (Recorded g q pc s) := by
  letI := decideParents s.frame.size
  unfold Recorded CheckedProc.occupiedAt
  generalize q.unwindAt pc = unwind
  generalize q.occupancy[pc]? = mask
  cases unwind
  case' nil => simp only [List.nodup_nil,List.not_mem_nil,false_iff,false_implies,implies_true,true_and]
  case' cons i rest =>
    let owners := indexedMembers (i :: rest).length (i :: rest)
    letI := decideMembers owners
  all_goals repeat' first | exact decideIndexed s.frame _ | refine @instDecidableAnd _ _ inferInstance ?_

def advance (g : Env) (s : Point) (op : Op) (ok : Bool) : Point :=
  ⟨result g (retire g s.frame op) op ok, (VacantSuffix.effect s.vacancy ok op g.plan).join⟩

def refuses (g : Env) (pc : Nat) (s : Point) (op : Op) : Bool :=
  g.caller.mayRefuse g.withoutErr pc op && (VacantSuffix.put? s.vacancy op).isNone

/-- A refused subview preflight has not transferred its actuals. Its
    continuation must accept the original frame as well as a callee refusal. -/
inductive Next (g : Env) (pc : Nat) (s : Point) : Instr → Nat → Point → Prop
  | jump : Next g pc s (.jump dst) dst s
  | success : Next g pc s (.step op yes no) yes (advance g s op true)
  | refusal : refuses g pc s op → Next g pc s (.step op yes no) no (advance g s op false)
  | preflight : ws ≠ [] → Next g pc s (.step (.call n ts args ws) yes no) no s

inductive Local (g : Env) (s : Point) : Instr → Prop
  | jump : Local g s (.jump k)
  | fault : Local g s .fault
  | ret : Returns g s.frame ok → Local g s (.ret ok)
  | step : HasOperands g op → Reads g (retire g s.frame op) op → Retirable g s.frame op → Local g s (.step op y n)

def Site (g : Env) (notes : Notes) (q : CheckedProc) (pc : Nat) (s : Point) : Prop :=
  Recorded g q pc s ∧ ∃ ins, q.code[pc]? = some ins ∧ Permitted g notes q pc ins ∧ Local g s ins ∧
    ∀ k t, Next g pc s ins k t → k < q.code.size ∧ Flows g notes k t

def Procedure (p : Checked) (notes : Notes) (q : CheckedProc) : Prop :=
  let g := env p q.decl notes.plan
  Boundary g notes ∧
    if body q then
      0 < q.code.size ∧ Flows g notes 0 ⟨entry g,none⟩ ∧
        ∀ pc < q.code.size, ∀ s, notes.point q.decl.name pc = some s → Site g notes q pc s
    else q.code.isEmpty

structure WellTyped (p : Checked) (root : String) (notes : Notes) : Prop where
  entry : Found (p.findProc? root) (fun q => body q)
  procedures : (p.procs.map (·.decl.name)).Nodup
  records : (p.records.map (·.name)).Nodup
  fields : ∀ r ∈ p.records, Nominal p.records r
  preservation : CallFrame.validates p notes.plan
  permissions : Closed p.records notes.permissions
  shared : Retains p notes.active notes.shared
  grants : protocols p → ∀ q ∈ p.procs, Protocols p q (notes.grants.getD q.decl.name {}) notes.faulty
  atProc : ∀ q ∈ p.procs, Procedure p notes q

/-- The least closure of the real initial instruction under ordinary
    successors and body calls. This includes loops and recursive activations. -/
inductive Reached (p : Checked) (root : String) (notes : Notes) : CheckedProc → Nat → Prop
  | enter : p.findProc? root = some q → Reached p root notes q 0
  | next : Reached p root notes q pc → q.code[pc]? = some ins →
      Next (env p q.decl notes.plan) pc ((notes.point q.decl.name pc).getD default) ins k t → Reached p root notes q k
  | callback : Reached p root notes q pc → q.code[pc]? = some (.step (.call n ts args ws) y z) →
      p.findProc? n = some provider → provider.decl.callback = some (cb,types) →
      p.findProc? cb = some target → body target → Reached p root notes target 0
  | call : Reached p root notes q pc → q.code[pc]? = some (.step (.call n ts args ws) y z) →
      p.findProc? n = some target → body target → Reached p root notes target 0

theorem reachable_typed (typed : WellTyped p root notes) (path : Reached p root notes q pc) :
    q ∈ p.procs ∧ body q ∧ pc < q.code.size ∧
      ∃ s, notes.point q.decl.name pc = some s ∧ Site (env p q.decl notes.plan) notes q pc s := by
  have atBody (q) (hq : q ∈ p.procs) (resolved : body q) := typed.atProc q hq |>.2
  have start (n) (q) (found : p.findProc? n = some q) (resolved : body q) :
      q ∈ p.procs ∧ body q ∧ 0 < q.code.size ∧
        ∃ s, notes.point q.decl.name 0 = some s ∧ Site (env p q.decl notes.plan) notes q 0 s := by
    rw [Checked.findProc?_eq] at found
    have hq := List.mem_of_find?_eq_some found
    have ok := atBody q hq resolved
    simp only [resolved,if_true] at ok
    obtain ⟨nonempty,⟨s,atPC,_⟩,all⟩ := ok
    exact ⟨hq,resolved,nonempty,s,atPC,all _ nonempty s atPC⟩
  induction path with
  | enter found =>
    obtain ⟨q,lookup,impl⟩ := typed.entry
    cases Option.some.inj (lookup.symm.trans found)
    exact start _ _ found impl
  | call _ _ found impl _ => exact start _ _ found impl
  | callback _ _ _ _ found impl _ => exact start _ _ found impl
  | next _ fetched edge ih =>
    obtain ⟨hq,impl,_,s,atPC,_,ins,here,_,_,next⟩ := ih
    cases Option.some.inj (here.symm.trans fetched)
    simp only [atPC,Option.getD_some] at edge
    obtain ⟨bound,t,target,_⟩ := next _ _ edge
    have ok := atBody _ hq impl
    simp only [impl,if_true] at ok
    exact ⟨hq,impl,bound,t,target,ok.2.2 _ bound t target⟩

end Vive.Core.Typing
