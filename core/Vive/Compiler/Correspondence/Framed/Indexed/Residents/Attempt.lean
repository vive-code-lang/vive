-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Operations.Run
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Samples

/-! An individual subscript accepts exactly when its collection
    contains that element. This also covers an evaluation that
    exits on this subscript before reaching the final copy. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Residents
open Core Reference
open Frame.Order.Serial (Entry Stack Visit)
open FrameOccupancy.Composition (resident)

structure Attempt (σ : Type) where
  run : Operations.Execution σ
  ty : Ty
  src : Nat
  loan : Nat
  raw : Reference.Value
  index : UInt64

def Attempt.sample (a : Attempt σ) (x : Index) := Sample.mk x a.run.visit a.index
def Attempt.item? (a : Attempt σ) := resident (material a.raw) a.index.toNat

def Attempt.result (a : Attempt σ) : Effect :=
  let v := a.run.visit
  match a.item? with
  | none => ⟨false,v.slots,v.mem⟩
  | some item => ⟨true,v.slots.set! a.loan (some (.reference item)),v.mem⟩

structure AtCell (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (ks : List Machine.Continuation) (v : Visit σ) (x : Index) (a : Attempt σ) : Prop where
  call : Operations.Performed p policy oracle worker ks v x.value.ready (.borrowCell a.loan a.src x.value.value) a.run
  shape : (element a.ty).isSome
  bound : a.loan < a.run.visit.slots.size
  parent : liveAt a.run.visit.slots a.src = .ok a.raw
  position : readArg a.run.visit.slots x.value.value = .ok a.index
  outcome : a.run.out = a.result

variable {σ : Type} {p : Frame.Order.Program} {worker root : Entry σ} {v : Visit σ} {s : Slots}
  {policy : RunPolicy} {oracle : Provider.Oracle σ} {x : Index} {a : Attempt σ}

private theorem unwrapped (ran : runOp policy s m (.borrowCell dst src arg) = .ok out)
    (at_ : liveAt s src = .ok raw) (i : readArg s arg = .ok n) :
    resident (material raw) n.toNat = resident raw n.toNat := by
  simp only [runOp,i,at_,bind,Except.bind] at ran
  cases raw <;> try rfl
  case reference val => cases val <;> first | rfl | contradiction

theorem Cell.attempt (cell : Cell p worker.proc x stop src loan) (kind : element ty = some row)
    (typed : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : v.here p policy oracle worker x.value.ready) :
    ∃ a, AtCell p policy oracle worker ks v x a ∧ a.src = src ∧ a.ty = ty := by
  obtain ⟨run,got⟩ := cell.read.performed typed saved now
  obtain ⟨carrier,n,at_,index,result⟩ := Cells.borrowed got.source
  have width := (typed.current saved got.here.active).width
  refine ⟨⟨run,ty,src,loan,carrier,n⟩,⟨got,by simp [kind],width.symm ▸ cell.width,at_,index,?_⟩,rfl,rfl⟩
  simp only [Attempt.result,Attempt.item?,unwrapped got.source at_ index]
  rcases result with ⟨item,hit,ok⟩ | ⟨none_,no⟩
  · rw [hit,ok]
  · cases h : resident carrier n.toNat
    · exact no
    · exact (none_ ⟨_,h⟩).elim

theorem AtCell.actual (h : AtCell p policy oracle worker ks v x a) : (a.sample x).actual p policy oracle worker :=
  ⟨h.call.here,h.position⟩

theorem AtCell.accepted (h : AtCell p policy oracle worker ks v x a) : a.run.out.ok = a.item?.isSome := by
  rw [h.outcome]
  simp only [Attempt.result]
  cases a.item? <;> rfl

theorem AtCell.refusal (h : AtCell p policy oracle worker ks v x a) (missing : a.item? = none) :
    let at_ := a.run.visit
    Machine.advance p.graph policy ⟨worker.proc,at_.pc,at_.slots⟩ ks at_.mem =
      .ok (.next ⟨worker.proc,a.run.cmd.no,at_.slots⟩ ks at_.mem) := by
  simpa [Operations.Execution.next,h.outcome,Attempt.result,missing] using h.call.step

theorem AtCell.acquired (h : AtCell p policy oracle worker ks v x a) (hit : a.item? = some item) :
    let at_ := a.run.visit
    let slots := at_.slots.set! a.loan (some (.reference item))
    liveAt slots a.loan = .ok (.reference item) ∧ Machine.advance p.graph policy ⟨worker.proc,at_.pc,at_.slots⟩ ks at_.mem =
      .ok (.next ⟨worker.proc,a.run.cmd.yes,slots⟩ ks at_.mem) := by
  refine ⟨by simp [liveAt,Array.set!_eq_setIfInBounds,h.bound],?_⟩
  simpa [Operations.Execution.next,h.outcome,Attempt.result,hit] using h.call.step

end Vive.Compiler.Correspondence.Framed.Indexed.Residents
