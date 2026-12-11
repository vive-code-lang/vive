-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Activations
import Vive.Core.Reference.Interleaving.Runnable.Banks
import Vive.Core.Reference.Interleaving.Runnable.Prefix
import Vive.Core.Reference.FrameOccupancy.Ready
import Vive.Core.Reference.FrameOccupancy.Composition.Sites

/-! Check the physical operands each scheduled instruction reads. The
    ownership proof supplies the corresponding flow facts at every live
    worker and types the actual inputs given to a provider. -/
namespace Vive.Core.Reference.Interleaving.Runnable
open Scheduler (Activation World)
open FrameOccupancy.Composition

private def resolveWorkers (p : Checked) (q : CheckedProc) (pc : Nat) : Result Unit := do
  let site ← Parallel.site q pc
  let _ ← Machine.findProc p site.left.name
  let _ ← Machine.findProc p site.right.name
  return ()

private def readsPayload (row : Facts) : Vive.Std.ProtocolOp Nat → Prop
  | .sendWord _ i => WordOperand row (.reg i)
  | _ => True

private instance (row op) : Decidable (readsPayload row op) := by
  unfold readsPayload; split <;> infer_instance

private def operands (p : Checked) (q : CheckedProc) (pc : Nat) (row : Facts) : Op → Prop
  | .joinStart => (resolveWorkers p q pc).isOk
  | .call name _ xs ws => (Machine.findProc p name).isOk ∧ WindowsReady row xs ws
  | .protocol op => readsPayload row op
  | .bank op => BankOperands row op
  | .choice => True
  | op => Ready p.records row op

private instance (p q pc row op) : Decidable (operands p q pc row op) := by
  unfold operands; split <;> infer_instance

private def operandsAt (p : Checked) (q : CheckedProc) (pc : Nat) (row : Facts) : Instr → Bool
  | .step op .. => decide (operands p q pc row op)
  | _ => true

private abbrev Site (p : Checked) (q : CheckedProc) (rows : Rows) (i : Fin q.code.size) :=
  (state rows i).size = q.decl.slots.length → operandsAt p q i (factsAt p.records q.decl rows i) q.code[i]

private abbrev Body (src : Program) (p : Checked) (q : CheckedProc) :=
  ∀ rows ∈ (Check.flowStates src q.decl q.code p.withoutErr (CallFrame.infer p)).toOption.toList,
    ∀ i, Site p q rows i

/-- A hosted activation supplies a resolved procedure and a full flow
    row. These are the sites where the scheduler needs operand proofs. -/
def Plan (src : Program) (p : Checked) (names : List String) :=
  ∀ name ∈ names, ∀ q ∈ (p.findProc? name).toList, Body src p q

instance (src p names) : Decidable (Plan src p names) := by unfold Plan; infer_instance

private def checkRows (p : Checked) (name : String) (q : CheckedProc) (rows : Rows) :
    Certification.Result (PLift (∀ i, Site p q rows i)) := do
  let slots := q.decl.slots.toArray
  let read := Check.Ordinals.ofArray q.decl slots rfl
  Certification.indices (P := Site p q rows) fun i => do
    if live : (state rows i).size = slots.size then
      let row := observed p.records q.decl (state rows i) read
      if valid : operandsAt p q i row q.code[i] then return ⟨fun _ => valid⟩
      throw ⟨name,some i,"the current flow facts do not establish all scheduler operands"⟩
    else return ⟨fun same => (live (by simpa [slots] using same)).elim⟩

private def checkBody (src : Program) (analysis : Thunk (FlowPlan p)) (name : String) (q : CheckedProc) :
    Certification.Result (PLift (Body src p q)) := do
  if empty : q.code.size = 0 then return ⟨by intro _ _ i; have := i.isLt; omega⟩
  let plan := analysis.get
  let sites ← Certification.all (checkRows p name q)
    (Check.flowStates src q.decl q.code plan.total plan.calls).toOption.toList
  return ⟨by unfold Body; rw [← plan.calls_eq,← plan.total_eq]; exact sites.down⟩

def check (src : Program) (p : Checked) (names : List String) : Certification.Result (PLift (Plan src p names)) :=
  let plan := Thunk.mk fun _ => FlowPlan.infer p
  Certification.all (fun name => Certification.all (checkBody src plan name) (p.findProc? name).toList) names

/-- Every issued foreign request with declared operands can be processed.
    A successful attempt may suspend without a reply. -/
def Accepts (p : Checked) (names : List String) (driver : Hosted.Driver σ) :=
  ∀ q, Hosted.Registered p names q → q.decl.nativeLeaf.isSome →
    ∀ input, FrameOccupancy.Composition.Inputs p.records q.decl input → ∀ mem host, (driver q.decl input mem host).isOk

variable {a : Activation} {w : World} {driver : Hosted.Driver σ} {host : σ}

private theorem instruction (accepts : Accepts p names driver) (typed : Hosted.Site src p names a.frame)
    (seen : Matches p.records input row a.frame.slots) (width : Aligned a)
    (at_ : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (ok : operands p a.frame.proc a.frame.pc row op) :
    Data p cfg policy a w driver host (.step op y n) := by
  unfold operands at ok
  split at ok
  · obtain ⟨_,ran⟩ := result ok
    obtain ⟨_,gate,ran⟩ := Result.bind_ok ran
    obtain ⟨_,left,ran⟩ := Result.bind_ok ran
    obtain ⟨_,right,_⟩ := Result.bind_ok ran
    exact .fork gate left right
  · obtain ⟨_,resolved⟩ := result ok.1
    obtain ⟨_,inputs⟩ := seen.prepares ok.2
    refine .call resolved (by rw [inputs]; rfl) ?_
    intro actual parents got foreign
    obtain ⟨callee,valid⟩ := typed.call at_ resolved got
    exact accepts _ callee foreign actual valid _ _
  · apply Data.protocol
    intro _ i eq
    rw [eq] at ok
    change WordOperand row (.reg i) at ok
    obtain ⟨_,word⟩ := seen.word ok
    rw [word]; rfl
  · exact .bank (runsBank seen width ok)
  · exact .choice
  · obtain ⟨_,ran⟩ := seen.runs ok
    exact .primitive (by assumption) ran

private theorem Plan.local_ (ok : Plan src p names) (accepts : Accepts p names driver) (width : Aligned a)
    (typed : Hosted.Site src p names a.frame) (inside : a.frame.pc < a.frame.proc.code.size) :
    ∃ instr, a.frame.proc.code[a.frame.pc]? = some instr ∧ Data p cfg policy a w driver host instr := by
  obtain ⟨name,known,found⟩ := typed.known
  have checked := ok name known a.frame.proc (by rw [found]; simp)
  obtain ⟨size,rows,compute,live,input,seen⟩ := typed.typed
  have at_ := checked rows (by simp [compute,Except.toOption]) ⟨_,inside⟩ (live.size_eq.trans size)
  have hit_ := getElem?_pos a.frame.proc.code a.frame.pc inside
  refine ⟨_,hit_,?_⟩
  cases instr : a.frame.proc.code[a.frame.pc] with
  | ret => exact .ret
  | fault => exact .fault
  | jump => exact .jump
  | step =>
    rw [instr] at hit_
    simp only [Fin.getElem_fin,instr,operandsAt,decide_eq_true_eq] at at_
    exact instruction accepts typed seen width hit_ at_

private theorem visited (visits : Hosted.Visits src p names policy q args t) (here : Hosted.focus path t = some a) :
    Hosted.Site src p names a.frame ∧ a.frame.pc < a.frame.proc.code.size := by
  induction visits generalizing path with
  | active frame =>
    cases path <;> simp [Hosted.focus] at here
    cases here
    exact ⟨frame.site,frame.inside⟩
  | done => cases path <;> simp [Hosted.focus] at here
  | joining _ _ _ _ _ _ il ir =>
    cases path with
    | nil => contradiction
    | cons b rest => cases b <;> first | exact il here | exact ir here

theorem Plan.available (ok : Plan src p names) (accepts : Accepts p names driver) (width : Widths t)
    (grants : Grants p cfg t w)
    (visits : ∀ {path a}, Hosted.focus path t = some a → Hosted.Visits src p names policy q args t) :
    Available p cfg policy driver t w host := by
  refine ⟨grants,fun _ _ here => ?_⟩
  obtain ⟨typed,inside⟩ := visited (visits here) here
  exact ok.local_ accepts (width.focus here) typed inside

end Vive.Core.Reference.Interleaving.Runnable
