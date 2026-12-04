-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Registers
import Vive.C.Sync.Lock.Simulation

/-! Read the actual handle, guard descriptor or payload passed to a parsed vector access or synchronization primitive. The expected parameter shape checks the chosen element type, including at an inlined buffer transfer. Stage only the selected outputs and preserve the remaining caller cells. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}
open Lock (Kind Engine)

def modes (ty : TypeInfo) (op : Kind) :=
  let ref_ := Mode.mk desc true
  let input := Mode.mk desc false
  match op with
  | .vector .init | .vector .release => [ref_]
  | .vector .put => [ref_,⟨ty.shape,false⟩]
  | .vector .take => [ref_,⟨ty.shape,true⟩]
  | .provider .create => [input,Lock.result]
  | .provider .retain | .provider .release => [Lock.word]
  | .provider .lock => [Lock.word,Lock.word,ref_]
  | .provider .unlock => [Lock.word,input]
  | .provider .close => [Lock.word,ref_]

def operands (xs : Frame W α) : Kind → Option (Request W α)
  | .vector .init => some .init
  | .vector .put => do return .put (← readDesc xs 0) (← readItem xs 1)
  | .vector .take => (readDesc xs 0).map .take
  | .vector .release => (readDesc xs 0).map .free
  | .provider .create => (readDesc xs 0).map .create
  | .provider .retain => (readNum xs 0).map .retain
  | .provider .release => (readNum xs 0).map .release
  | .provider .lock => do return .lock (←readNum xs 0) (←readNum xs 1)
  | .provider .unlock => do return .unlock (←readNum xs 0) (←readDesc xs 1)
  | .provider .close => (readNum xs 0).map .close

def decode (ty : TypeInfo) (q : Question (Register W α) Unit) : Option (Request W α) := do
  let op ← Lock.kind q
  guard (q.modes == modes ty op)
  operands q.args op

def answer (xs : Frame W α) : Request W α → Reply W α → Option (Exit W α)
  | _,.refused => some ⟨.failure,xs⟩
  | .retain _,.ack | .release _,.ack | .unlock ..,.ack => some ⟨.success,xs⟩
  | .init,.buffer d | .free _,.buffer d => some ⟨.success,[buf d]⟩
  | .put _ v,.buffer d | .take _,.item d v => some ⟨.success,[buf d,item v]⟩
  | .create b,.id k => some ⟨.success,[buf b,num k]⟩
  | .lock k w,.buffer d => some ⟨.success,[num k,num w,buf d]⟩
  | .close k,.buffer d => some ⟨.success,[num k,buf d]⟩
  | _,_ => none

abbrev test (ty : TypeInfo) : Engine (Register Name Unit) Unit Name Unit := ⟨symbolic,decode ty,answer⟩
abbrev engine (ty : TypeInfo) (α : Type) : Engine (Register UInt64 α) Unit UInt64 α := ⟨concrete α,decode ty,answer⟩

variable (f : W → X) (g : α → β) (xs : Frame W α)

private theorem readN : readNum ((rename f g).slots xs) i = (readNum xs i).map f := by
  simp only [readNum,Lock.reads]
  cases Lock.read xs i with | none => rfl | some d => cases d <;> rfl

private theorem readB : readDesc ((rename f g).slots xs) i = (readDesc xs i).map (Buffer.map f) := by
  simp only [readDesc,Lock.reads]
  cases Lock.read xs i with | none => rfl | some d => cases d <;> rfl

private theorem readV : readItem ((rename f g).slots xs) i = (readItem xs i).map g := by
  simp only [readItem,Lock.reads]
  cases Lock.read xs i with | none => rfl | some d => cases d <;> rfl

private theorem args (op : Kind) :
    operands ((rename f g).slots xs) op = (operands xs op).map (Request.rename f g) := by
  cases op <;> rename_i k <;> cases k <;> simp only [operands,readN,readB,readV]
  all_goals first | rfl |
    (cases readDesc xs 0 <;> first | rfl | (cases readItem xs 1 <;> rfl)) |
    (cases readNum xs 0 <;> first | rfl | (cases readNum xs 1 <;> rfl) | (cases readDesc xs 1 <;> rfl))

private theorem asked (q : Question (Register W α) Unit) (ok : decode ty q = some r) :
    decode ty (Native.Bind.question (rename f g) q) = some (r.rename f g) := by
  obtain ⟨op,kind,valid⟩ := Option.bind_eq_some.mp ok
  have seen : Lock.kind (Native.Bind.question (rename f g) q) = some op := kind
  have ms : (Native.Bind.question (rename f g) q).modes = q.modes := rfl
  unfold decode
  rw [seen,ms]
  by_cases fits : q.modes = modes ty op
  · simp [fits,guard,bind,Option.bind] at valid ⊢
    change operands ((rename f g).slots q.args) op = _
    rw [args,valid]; rfl
  · simp [fits,guard,Option.bind,bind] at valid

private theorem answered (r : Request W α) (v : Reply W α) :
    answer ((rename f g).slots xs) (r.rename f g) (v.rename f g) = (answer xs r v).map (rename f g).result := by
  cases r <;> cases v <;> rfl

theorem Input.refines (x : Input α) : Lock.Refines x.bind x.number (fun _ => x.item) (test ty) (engine ty α) :=
  ⟨x.preserves,fun q _ h => asked _ _ q h,answered _ _⟩

end Vive.C.Sync.Carried
