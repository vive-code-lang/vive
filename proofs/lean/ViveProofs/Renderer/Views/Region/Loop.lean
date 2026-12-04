-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Inputs

/-!
# Result and effects of the active arithmetic helper

The C loop tests and increments a uint64_t counter. The fold visits
exactly the mathematical interval from its starting index up to the
exclusive limit. The relation admits all outcomes of the ambient
formula, including its changes to the host state. The shape proof
supplies every load and the loop increment cannot wrap.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open IEEE.Ambient (bits wordBits)
open IEEE.Ambient.Reduction (fold operation)
open C.Views.Region

theorem increment {i l : UInt64} (before : i < l) : (i+1).toNat = i.toNat+1 := by
  have hi := UInt64.toNat_lt l
  rw [UInt64.lt_iff_toNat_lt] at before
  rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]

variable {k : Kernel} {args : Args} {views : Nat → ByteView} {m : Memory} {p : Bool}
variable {host : IEEE.Ambient.Formula.Host σ} {out : IEEE.Raw k.data.p} {last : σ}
variable (matches_ : k.Agrees) (supplied : Inputs k.data args views m) (allowed : k.shape.admits args)
include matches_ supplied allowed

private theorem computes (n : Nat) (i : UInt64) (accum : IEEE.Raw k.data.p) (st : σ)
    (lower : k.data.initial.eval args.values ≤ i) (todo : (args.values k.data.limit).toNat-i.toNat = n) :
    Loop k.data ⟨some p,true⟩ args host i accum st out last ↔
      fold host k.data.p k.data.expr (words k.data args.values views m) i.toNat accum n st out last := by
  induction n generalizing i accum st with
  | zero =>
    have exit_ : ¬ i < args.values k.data.limit := by rw [UInt64.lt_iff_toNat_lt]; omega
    constructor
    · intro seq
      cases seq with
      | finish => exact ⟨rfl,rfl⟩
      | advance lt => contradiction
    · rintro ⟨rfl,rfl⟩
      exact .finish exit_
  | succ n ih =>
    have enter : i < args.values k.data.limit := by rw [UInt64.lt_iff_toNat_lt]; omega
    have next := increment enter
    have ge : k.data.initial.eval args.values ≤ i+1 := by
      rw [UInt64.le_iff_toNat_le] at lower ⊢
      omega
    have left : (args.values k.data.limit).toNat-(i+1).toNat = n := by omega
    have after := fun v state => ih (i+1) v state ge left
    rw [next] at after
    have read := elements (big := p) matches_ supplied allowed lower enter
    constructor
    · intro seq
      cases seq with
      | finish => contradiction
      | advance _ load calc_ run =>
        cases Option.some.inj (load.symm.trans read)
        exact ⟨_,_,calc_,(after _ _).mp run⟩
    · rintro ⟨x,mid,step_,rest⟩
      exact .advance enter read step_ ((after _ _).mpr rest)

omit matches_ supplied allowed in
def reduction (d : Data) (values : Nat → UInt64) (views : Nat → ByteView) (m : Memory) (host : IEEE.Ambient.Formula.Host σ) :=
  let start := (d.initial.eval values).toNat
  let seed := bits d.p (d.seed.eval values)
  fold host d.p d.expr (words d values views m) start seed ((values d.limit).toNat - start)

theorem executes : k.data.Runs ⟨some p,true⟩ args host st out last ↔ reduction k.data args.values views m host st out last := by
  exact computes matches_ supplied allowed _ _ _ _ (by simp) rfl

theorem output {result : UInt64} (rt : C.Views.Runtime.Active env big header)
    (active : C.Preprocessor.Arithmetic.enabled rt.source.macros) :
    k.data.publishes rt.host args host st result last ↔
      ∃ value, reduction k.data args.values views m host st value last ∧ result = wordBits value := by
  simp only [Data.publishes,both_orders rt active,executes matches_ supplied allowed]

end ViveProofs.Renderer.Views.Region
