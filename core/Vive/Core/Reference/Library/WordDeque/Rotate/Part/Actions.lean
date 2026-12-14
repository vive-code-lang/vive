-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Part.Choices

namespace Vive.Core.Reference.Library.WordDeque.Rotate.Part
open Adapter
variable {α : Type} [Resident α]

private theorem direction (x : Input α (.move d)) : IR.Cmp.le.eval x.val.a x.val.b = decide (d=.left) := by
  have ord := x.property.2
  unfold Run.dir at ord
  have side : (x.val.a.toNat ≤ x.val.b.toNat) ↔ d=.left := by cases d <;> split at ord <;> simp_all
  simpa [side] using cmp_le x.val.a.toNat_lt x.val.b.toNat_lt

def compare (t : Phase) (op : IR.Cmp) (a b : Number Term) : Option (Comparison (env (α:=α) t) op a b) :=
  match t,op,a,b with
  | .move d,.le,.ref (.var .left),.ref (.var .right) => some ⟨decide (d=.left),direction⟩
  | .stop,.eq,.ref (.var .rest),.lit n =>
    if h : n=0 then some ⟨true,fun x => by
      change IR.Cmp.eq.eval x.val.rest.toUInt64 n = _
      rw [show x.val.rest=0 from x.property,h];rfl⟩ else none
  | .move _,.eq,.ref (.var .rest),.lit n =>
    if h : n=0 then some ⟨false,fun x => by
      change IR.Cmp.eq.eval x.val.rest.toUInt64 n = _
      have lt := Nat.lt_of_le_of_lt x.val.fits x.val.valid.length
      rw [h,isZero lt]; exact decide_eq_false (Nat.ne_of_gt x.property.1)⟩ else none
  | _,_,_,_ => none

def worker [DecidableEq Instr] (p : Checked) (t : Phase) : Summarize (env (α:=α) t) p := fun q f m => do
  let some (.word (.ref a)) := (f[0]? : Option Slot) | none
  Wrap.worker (.ref a) (.ref Term.cap) (.ref (Term.wrap a)) (fun _ => rfl) q f m

private theorem address (x : Input α t) (s : Frame) (mark : s.number? arg = some (.ref term))
    (val : Term.eval x.val term = n.toUInt64) (fits : n ≤ x.val.deq.cap) :
    Image.Address ((values x.val).slots s) arg n := by
  have raw := (values x.val).arg mark
  change readArg _ _ = .ok (Term.eval x.val term) at raw
  rw [val] at raw
  exact .ofWord raw (Nat.lt_of_le_of_lt fits x.val.valid.word)

def primitive (t : Phase) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env (α:=α) t) op f m) :=
  match t,op with
  | t,.select cmp i a b yes no => selection t cmp i a b yes no f m
  | .move d,.smoveWithin i a b c =>
    if h : f.object? i = some false ∧ f.number? a = some (.ref (Term.first d)) ∧
       f.number? b = some (.ref (Term.stop d)) ∧ f.number? c = some (.ref (Term.dest d)) then
      some ⟨true,f.set! i (.object true),m,fun x => by
        obtain ⟨held,first,last,dest⟩ := h
        let w := values x.val
        have s : Image.Holds (w.slots f) i x.val.deq.image := .inl (w.held held)
        obtain ⟨l,u,v,_⟩ := Term.reaches x
        have ok := live x
        have start := address x f first l (Nat.le_trans (Nat.le_add_right ..) ok.start)
        have stop := address x f last u ok.start
        have target := address x f dest v (Nat.le_trans (Nat.le_add_right ..) ok.target)
        have move := ok.movable x.val.valid
        have same := ok.rotated_storage x.val.valid
        have landed : (turn d x.val.deq x.val.chunk) = x.val.moved := by unfold Run.moved;rw [x.property.2]
        dsimp only
        rw [s.transfer start target stop move,same,landed,Env.put]
        rfl⟩ else none
  | _,_ => none

end Vive.Core.Reference.Library.WordDeque.Rotate.Part
