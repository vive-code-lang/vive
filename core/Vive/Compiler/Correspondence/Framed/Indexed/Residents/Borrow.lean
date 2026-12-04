-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.PostedActions
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Loan
import Vive.Compiler.Correspondence.Framed.Indexed.Cells.Result

/-! Recover the value of a loan at the instant it was acquired.
    Its receipt contains the actual reads at that earlier prefix. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Residents
open Core Reference
open FrameOccupancy.Composition (resident)
open Frame.Order (Performs)
open Frame.Order.Serial (Entry Visit)

def material : Reference.Value → Reference.Value | .reference x => x | x => x

private theorem underlying (get : resident root i = some row) : resident (material root) i = some row := by
  cases root with
  | reference v => cases v <;> first | exact get | contradiction
  | _ => exact get

def Loan.read (s : Slots) (src : Nat) (v : Reference.Value) : Loan → Prop
  | .cell arg => ∃ root i, liveAt s src = .ok root ∧ readArg s arg = .ok i ∧ resident (material root) i.toNat = some v
  | .member path => readPlace s src path = .ok v

variable {s : Slots} {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {worker : Entry σ} {finish : Visit σ} {how : Loan}

private theorem Loan.acquired (ran : Performs g dec policy s (how.op dst src) e ok t)
    (pass : ∀ arg, how = .cell arg → ok = true) :
    ∃ v, how.read s src v ∧ t = s.set! dst (some (.reference v)) := by
  cases how with
  | cell arg =>
    have yes := pass arg rfl
    cases ran with
    | denied _ => contradiction
    | scheduled obs => cases obs
    | primitive raw =>
      obtain ⟨root,i,input,pos,held⟩ := Cells.borrowed raw
      rcases held with ⟨v,lookup,rfl⟩ | ⟨_,rfl⟩
      · exact ⟨v,⟨root,i,input,pos,underlying lookup⟩,rfl⟩
      · contradiction
  | member path =>
    cases ran with
    | denied _ => contradiction
    | scheduled obs => cases obs
    | primitive raw =>
      obtain ⟨item,selected,done⟩ := Result.bind_ok raw
      cases done
      exact ⟨item,selected,rfl⟩

abbrev Width (worker : Entry σ) := (entrySlots worker.proc worker.args).size = worker.proc.decl.slots.length

theorem Held.previous (site : Held p worker.proc lo hi dst src how) (width : Width worker)
    (at_ : finish.here p policy oracle worker hi) :
    ∃ (before : Visit σ) (v : Reference.Value), before.here p policy oracle worker lo ∧
      Visit.Before p.graph policy oracle before finish ∧ how.read before.slots src v ∧
      liveAt finish.slots dst = .ok (.reference v) := by
  obtain ⟨y,n,op,edge⟩ := site.site
  obtain ⟨a,issued,rest⟩ := at_.previous site.order op site.forward (Nat.le_refl hi)
  have pass (arg) (eq : how = .cell arg) : a.ok = true := by
    rw [eq] at edge
    exact issued.accepted (of_decide_eq_true edge)
  obtain ⟨item,selected,out⟩ := Loan.acquired issued.source pass
  have size : dst < a.prior.slots.size := by rw [issued.here.active.actual.size,width]; exact site.width
  refine ⟨a.prior,item,issued.here,rest.before issued,selected,?_⟩
  rw [rest.kept site.stable,out]
  simp [liveAt,Array.set!_eq_setIfInBounds,size]

end Vive.Compiler.Correspondence.Framed.Indexed.Residents
