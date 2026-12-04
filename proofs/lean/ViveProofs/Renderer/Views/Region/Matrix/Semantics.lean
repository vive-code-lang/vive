-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Matrix.Semantics
import ViveProofs.Renderer.Views.Region.Matrix.Equivalent

/-!
Relate the recognized C loops and the checked Core invocation to a row-major problem with mathematical indices. Shape admission is exactly the fits predicate.
-/

namespace ViveProofs.Renderer.Views.Region.Matrix

open Vive Core Reference
open C.Views.Region (Args bytes layout width)
open C.Views.Region.Matrix (Kernel sizes Column Rows)
open Native.ViewC.Region.Matrix (recipe)
open IEEE.Ambient (bits wordBits)
open IEEE.Ambient.Reduction (fold)
open Interleaving (Confined)
variable {k : Kernel} {args : Args} {views : Nat → ByteView} {m : Memory} {big : Bool}
variable {host : IEEE.Ambient.Formula.Host σ} {last : σ} {out : Memory}
variable (ok : C.Views.Region.Matrix.valid k) (active : k.admits args) (mem : Buffers args views m)
open Reference.Ambient.Region.Matrix (Problem)

def problem (k : Kernel) (cols : UInt64) (views : Nat → ByteView) : Problem :=
  ⟨k.p,k.expr,bits k.p k.seed,views 0,layout k.p k.inputBig,views 1,layout k.p k.outputBig,cols.toNat⟩

include ok mem in
theorem fits : k.admits args ↔ (problem k (args.values 3) views).fits (args.values 2).toNat := by
  rw [accepted ok]
  simp [Covers,sizes,Problem.fits,problem,field,mem.source.length,mem.dest.length,(size _).1]

private theorem same_fold (n i : Nat) (eq : ∀ j, i ≤ j → j < i+n → xs j = ys j) (v : IEEE.Raw p) :
    fold host p expr xs i v n = fold host p expr ys i v n := by
  induction n generalizing i v with
  | zero => rfl
  | succ n ih =>
    have next := ih (i+1) (by intro j h le; apply eq <;> omega)
    simp only [fold,eq i (by omega) (by omega),next]

include ok active in
theorem row (i : UInt64) (enter : i < args.values 2) :
    (recipe k).inner.sum (input args views m i) host = (problem k (args.values 3) views).row host m i.toNat := by
  let a := problem k (args.values 3) views
  have eq (j : Nat) (_ : 0 ≤ j) (lt : j < 0+(args.values 3).toNat) :
      (recipe k).inner.samples (input args views m i) j = a.read m i.toNat j := by
    have hi := UInt64.toNat_lt (args.values 3)
    have exact_ : j.toUInt64.toNat = j := Nat.mod_eq_of_lt (by omega)
    have in_ : j.toUInt64 < args.values 3 := by rw [UInt64.lt_iff_toNat_lt,exact_]; omega
    have h := (load_span (size_pos k.p) _ ((accepted ok).mp active) enter in_).1
    dsimp only [sizes] at h
    have got := samples (k := k) args views m i j.toUInt64
    rw [h,exact_] at got
    simpa only [Problem.read,a,problem,field] using got
  exact same_fold (args.values 3).toNat 0 eq (bits k.p k.seed)

include ok active in
theorem save (i : UInt64) (enter : i < args.values 2) (v : IEEE.Raw k.p) :
    (recipe k).write (input args views m i) v = (problem k (args.values 3) views).save m i.toNat v := by
  have h := (store_span (size_pos k.p) _ ((accepted ok).mp active) enter).1
  rw [(size _).1] at h
  simp only [Reference.Ambient.Region.Matrix.Map.write,Reference.Ambient.Region.Matrix.Map.offset,Problem.save,
    recipe,problem,input,field,h]

include ok active in
theorem natural (i : UInt64) (n : Nat) (span : i.toNat+n ≤ (args.values 2).toNat) :
    (recipe k).fold host (input args views m i) n st out last ↔
      (problem k (args.values 3) views).run host m i.toNat n st out last := by
  induction n generalizing i m st with
  | zero => rfl
  | succ n ih =>
    have lt : i < args.values 2 := by rw [UInt64.lt_iff_toNat_lt]; omega
    have inc := increment lt
    let a := problem k (args.values 3) views
    have next (v : IEEE.Raw k.p) mid :
        (recipe k).fold host ((recipe k).next (input args views m i) v) n mid out last ↔
          a.run host (a.save m i.toNat v) (i.toNat+1) n mid out last := by
      dsimp only [a]
      rw [←inc,←save ok active i lt]
      exact ih (m := (recipe k).write (input args views m i) v) (i+1) (by omega)
    change (∃ v mid, (recipe k).inner.sum (input args views m i) host st v mid ∧
      (recipe k).fold host ((recipe k).next (input args views m i) v) n mid out last) ↔ _
    rw [row ok active i lt]
    simp only [next]
    rfl

include ok active mem in
theorem core (code : Reference.Ambient.Region.Matrix.Code (recipe k) p q)
    (same : ViveProofs.Arithmetic.Ambient.Region.Service code.cycle oracle host) :
    Observes k p policy oracle q args views m st res out last ↔
      (problem k (args.values 3) views).run host m 0 (args.values 2).toNat st out last ∧
        res = result k args views m := by
  rw [reference ok active mem code same,natural ok active 0 _ (by simp)]
  rfl

include ok active mem in
theorem helper :
    Rows k ⟨some big,true⟩ host args 0 st heap last ↔
      ∃ out, heap = out.regions ∧ (problem k (args.values 3) views).run host m 0 (args.values 2).toNat st out last ∧
        Confined (Interleaving.covers (views 1)) m out := by
  rw [exact_rows ok active mem]
  simp only [natural ok active 0 (args.values 2).toNat (by simp),UInt64.toNat_zero]

end ViveProofs.Renderer.Views.Region.Matrix
