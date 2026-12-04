-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Ordered.Equivalent
import Vive.Core.Reference.Ambient.Region.Ordered.Semantics

/-!
Exact mathematical results for both phases of the ordered matrix problem, with a byte-level frame condition for the postlude.
-/

namespace ViveProofs.Renderer.Views.Region.Ordered

open Vive Core Reference
open C.Views.Region (Args bytes layout width)
open C.Views.Region.Matrix (Kernel sizes)
open C.Views.Region.Ordered (Final Finish Runs admits element)
open Native.ViewC.Region.Matrix (recipe)
open Native.ViewC.Region.Ordered (tail)
open Reference.Ambient.Region.Ordered (write fold run)
open IEEE.Ambient (bits wordBits)
open Interleaving (Confined)
open Matrix (Buffers)
variable {k : Kernel} {args : Args} {views : Nat → ByteView} {m : Memory} {big : Bool} {i : UInt64}
variable {host : IEEE.Ambient.Formula.Host σ} {st last : σ} {out : Memory}
variable (ok : C.Views.Region.Matrix.valid k) (active : k.admits args) (mem : Buffers args views m)
open Reference.Ambient.Region.Ordered (value step solve accumulate)
open Reference.Ambient.Region.Matrix (Problem)
open Matrix (problem)

theorem postlude (i n : Nat) :
    fold (recipe k) host (input args views m) i n =
      accumulate (problem k (args.values 3) views) host m i n := by
  let a := problem k (args.values 3) views
  induction n generalizing m i with
  | zero => rfl
  | succ n ih =>
    have same : Reference.Ambient.Region.Ordered.operation (recipe k) host (input args views m) i = step a host m i := by
      simp [Reference.Ambient.Region.Ordered.operation,Reference.Ambient.Region.Ordered.head,Reference.Ambient.Region.Ordered.term,
        step,value,a,problem,recipe,input,Matrix.input]
    have eq (v : IEEE.Raw k.p) : write (recipe k) (input args views m) v = a.save m 0 v := by
      simp [write,Problem.save,a,problem,recipe,input,Matrix.input]
    have rest (v : IEEE.Raw k.p) :
        fold (recipe k) host {(input args views m) with mem:=write (recipe k) (input args views m) v} (i+1) n =
          accumulate a host (a.save m 0 v) (i+1) n := by
      rw [eq]
      exact ih (m := a.save m 0 v) (i+1)
    simp only [fold,accumulate,same,rest]
    rfl

include ok active in
theorem legal : run (recipe k) host (input args views m) st out last ↔
    solve (problem k (args.values 3) views) host m (args.values 2).toNat st out last := by
  let count := (args.values 2).toNat
  change (∃ m' mid, (recipe k).fold host (Matrix.input args views m 0) count st m' mid ∧
    fold (recipe k) host (input args views m') 1 (count-1) mid out last) ↔ _
  simp only [Matrix.natural ok active 0 count (by simp [count]),postlude]
  rfl

include ok mem in
theorem core (accept : admits k args) (f : Final)
    (code : Reference.Ambient.Region.Ordered.Code (tail k f) (recipe k) p q)
    (service_ : ∀ op, oracle (.ambient op) = Reference.Ambient.serve host (.ambient op)) :
    Matrix.Observes k p policy oracle q args views m st res out last ↔
      solve (problem k (args.values 3) views) host m (args.values 2).toNat st out last ∧
        res = Matrix.result k args views m := by
  have on := (guard_ ok).mp accept
  rw [←legal ok on]
  exact ViveProofs.Arithmetic.Ambient.Region.Ordered.execution code (service_ _) (service_ _) (ready ok on mem f) rfl

include ok mem in
theorem helper (accept : admits k args) :
    Runs k ⟨some big,true⟩ host args st heap last ↔
      ∃ m', heap = m'.regions ∧ solve (problem k (args.values 3) views) host m (args.values 2).toNat st m' last ∧
        Confined (Interleaving.covers (views 1)) m m' := by
  have on := (guard_ ok).mp accept
  simp only [←legal ok on]
  constructor
  · exact reflected ok on mem
  · rintro ⟨_,rfl,run,_⟩; exact (computed ok on mem run).1

def firstCell (a : Problem) := {a.dest with length := a.store.bytes}

private theorem first (a : Problem) (valid : Interleaving.valid m (firstCell a)) (v : IEEE.Raw a.p) :
    Confined (Interleaving.covers (firstCell a)) m (a.save m 0 v) := by
  have h := Interleaving.field (j := 0) (layout := a.store) (word := wordBits v) (firstCell a) valid (by simp [firstCell])
  simpa [Problem.save,firstCell,RepeatedStores.writeField] using h

/-- The second pass can change only the first output field. -/
theorem first_only (p : Problem) (valid : Interleaving.valid m (firstCell p)) (ran : accumulate p host m cursor n st out last) :
    Confined (Interleaving.covers (firstCell p)) m out := by
  induction n generalizing m cursor st with
  | zero => obtain ⟨rfl,_⟩ := ran; exact .refl
  | succ n ih =>
    obtain ⟨v,_,_,tail_⟩ := ran
    have w := first p valid v
    exact w.trans (ih (w.valid valid) tail_)

end ViveProofs.Renderer.Views.Region.Ordered
