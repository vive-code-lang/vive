-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Segments.Branches
import Vive.Compiler.Correspondence.Lexical.Facts

/-! Arithmetic facts for lexical loop ranks. Path assumptions supply
    interval bounds and strict comparisons. The checked amount of
    a modular increment determines exactly when it avoids wrap. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Segments
open Core.IR Symbolic

def added (i : Nat) : Term → Option Nat
  | .input j => if j = i then some 0 else none
  | .bin .add e (.lit k) => (added i e).map (· + k.toNat)
  | _ => none

theorem displacement {v : Inputs} {e : Term} (h : added i e = some k) (space : (v i).toNat + k < 2^64) :
    (e.eval v).toNat = (v i).toNat + k := by
  unfold added at h
  split at h
  · split at h
    · rename_i equal
      cases h
      simp [Term.eval,equal]
    · cases h
  · obtain ⟨n,hit,rfl⟩ := Option.map_eq_some'.mp h
    have eq := displacement (v := v) hit (by omega)
    simp only [Term.eval,Bin.eval,UInt64.toNat_add,eq]
    omega
  · cases h

def shrink (i : Nat) := Term.bin .sub (.input i) (.bin .shr (.input i) (.lit 1))

theorem halves (v : Inputs) (h : 1 < (v i).toNat) : ((shrink i).eval v).toNat < (v i).toNat := by
  have bound := (v i).toNat_lt
  simp [shrink,Term.eval,Bin.eval,UInt64.toNat_sub,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
  omega

def Lands (i : Nat) (stop : UInt64) (stride : Nat) (v : Inputs) := ∃ n, (v i).toNat + n*stride = stop.toNat

theorem Lands.advance (ok : Lands i goal k v) (step : added i e = some k) (positive : 0 < k)
    (more : (v i).toNat ≠ goal.toNat) (same : w i = e.eval v) :
    Lands i goal k w ∧ (v i).toNat < (w i).toNat := by
  obtain ⟨_|m,h⟩ := ok
  · simp_all
  rw [Nat.succ_mul] at h
  have b := goal.toNat_lt
  have advance := displacement (v := v) step (by omega)
  change (∃ n, (w i).toNat+n*k = goal.toNat) ∧ _
  simp only [same,advance]
  exact ⟨⟨m,by omega⟩,by omega⟩

def guarded (b : Branch) (t : Term) := Limits.infer (Facts.empty.includeAll b.1) t

theorem within {b : Branch} {v : Inputs} (known : Holds v b.1) (t : Term) :
    (t.eval v).toNat ≤ (guarded b t).hi :=
  ((guarded b t).valid (Facts.includes Facts.empty_valid known)).2

end Segments

end Termination

end Vive.Compiler.Correspondence.Lexical
