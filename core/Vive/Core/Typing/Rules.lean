-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Operands
import Vive.Core.Typing.Frame
import Vive.Core.Typing.Signature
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

attribute [local instance] equalFrame decideDistinct decideImplication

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

def Boundary (g : Env) (notes : Notes) : Prop :=
  Signature g ∧ (∀ use ∈ declaredUses g, use ∈ notes.permissions) ∧
  (∀ i ∈ ScalarInputs.readPositions g.caller, Found g.caller.args[i]? fun s =>
    s.live ∧ (s.ty.isScalar → (g.caller.name,i) ∈ notes.shared)) ∧
  (g.caller.nativeFault → g.caller.name ∈ notes.faulty) ∧
  ∀ cb ∈ g.caller.callback.toList, Found (g.callee cb.1) fun target =>
    cb.2.length = target.params.length ∧ (cb.1 ∈ notes.faulty → g.caller.name ∈ notes.faulty)

instance [Decidable (Signature g)] : Decidable (Boundary g n) := by
  let slots := Analysis.Indexed.ordinals g.caller.args
  unfold Boundary
  simp only [slots.property]
  infer_instance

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
@[inline] private def decideParents (n : Nat) (held : SlotState) :
    Decidable (∀ parent ∈ held.parents, parent < n) := by
  cases held
  case' loan roots => cases roots
  all_goals
    simp only [SlotState.parents,LoanOrigin.roots,List.forall_mem_cons,
      List.not_mem_nil,false_implies,implies_true,and_true]
    infer_instance

/-- Exclude a class of slot types once for the whole procedure. -/
abbrev AbsentType (g : Env) (test : Ty → Bool) := {absent : Bool // absent → ∀ i, test (g.ty i) = false}

@[inline] def absentType (g : Env) (test : Ty → Bool) (missing : test (default : Slot).ty = false) :
    AbsentType g test :=
  ⟨g.slots.all (fun slot => !test slot.ty), by
    intro h i
    unfold Env.ty Env.slot
    cases e : g.slots[i]? with
    | none => exact missing
    | some slot =>
      have known := Array.all_eq_true_iff_forall_mem.mp h slot (Array.mem_of_getElem? e)
      simpa using known⟩

def decideRecorded (empty : AbsentType g Ty.owns) : Decidable (Recorded g q pc s) := by
  letI := decideParents s.frame.size
  unfold Recorded CheckedProc.occupiedAt
  -- Check whether the slot can need unwinding before looking up its type.
  simp only [and_comm (a := Ty.owns _)]
  generalize q.occupancy[pc]? = mask
  cases q.unwindAt pc
  case' nil =>
    simp only [List.nodup_nil,List.not_mem_nil,false_iff,false_implies,implies_true,true_and]
    cases h : empty.val
    case' true => simp only [empty.property h,Bool.false_eq_true,and_false,not_false_eq_true,and_true]
  case' cons i rest =>
    cases rest
    case' nil => simp only [List.nodup_cons,List.not_mem_nil,List.nodup_nil,List.mem_singleton,forall_eq,true_and]
    case' cons j tail =>
      let owners := indexedMembers (i :: j :: tail).length (i :: j :: tail)
      letI := decideMembers owners
  all_goals try unfold Env.ty Env.slot
  all_goals repeat' first | exact decideIndexed s.frame _ | refine @instDecidableAnd _ _ inferInstance ?_

instance : Decidable (Recorded g q pc s) := decideRecorded ⟨false,by simp⟩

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
