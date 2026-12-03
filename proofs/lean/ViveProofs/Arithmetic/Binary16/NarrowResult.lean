-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Binary16.Payload
import ViveProofs.Arithmetic.Binary16.Interior
import ViveProofs.Arithmetic.Conversion.Library

/-!
# VC-001 · Narrowing from the actual selected binary16 library

The four instantiated workers select their binary32 or binary64
input fields and NaN policy. Each comparison in their recovered
decision trees agrees with the corresponding magnitude boundary.
The two interior leaves implement one nearest-even rounding, with
an exact carry into the exponent. `narrow_law` binds that result
to the full input word, including unused high bits for binary32.
`narrow_result` transports the law to a captured source program.
-/

namespace ViveProofs.Arithmetic.Binary16

open Vive.IEEE (Precision)
open Floating (Fields roundBits)
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Vive.Compiler.Correspondence.Conversion.Binary16
open Conversion.Scaling (natural times divide plus minus mask mask_of bit join join_rev)

variable {p : Precision} {v : Fields}
variable {env : Vive.Compiler.Correspondence.Lexical.Inputs} {s m : Term}
open Vive.Compiler.Correspondence.Conversion (Tree Expression)
open Conversion (File Returned WordLaw)

private theorem leaf (h : natural env t = n) :
    ∃ w, (Narrow.result t).eval env = some (.word w) ∧ w.toNat = n := ⟨_, rfl, h⟩

theorem stages_eval (h : Floating.Valid p v) (raw : Bool)
    (hs : natural env s = sign16 v) (hm : natural env m = Floating.magnitude p v) :
    ∃ w, (Narrow.stages p raw s m).eval env = some (.word w) ∧ w.toNat = pattern16 (target p raw v) := by
  have nanTest : (Test.ofCmp .lt (Narrow.infinite p) m).holds env ↔ bad p v := by
    change natural env (Narrow.infinite p) < natural env m ↔ _
    rw [nan_limit, hm]
    exact Floating.magnitude_nan h
  have maxTest : (Test.ofCmp .le (Narrow.overflow p) m).holds env ↔ lastTie p ≤ Floating.magnitude p v := by
    change natural env (Narrow.overflow p) ≤ natural env m ↔ _
    rw [overflow_limit, hm]
  have minTest : (Test.ofCmp .le m (Narrow.offset p 25)).holds env ↔ Floating.magnitude p v ≤ firstTie p*p.unit := by
    change natural env m ≤ natural env (Narrow.offset p 25) ↔ _
    rw [zero_limit, hm]
  have normTest : (Test.ofCmp .le (Narrow.offset p 14) m).holds env ↔ firstNormal p ≤ v.exponent := by
    change natural env (Narrow.offset p 14) ≤ natural env m ↔ _
    rw [normal_limit, hm]
    have := Floating.head_lt (k := firstNormal p) h
    omega
  simp only [Narrow.stages, Tree.eval, nanTest, maxTest, minTest, normTest]
  split
  · rename_i special
    rw [target_nan raw special]
    exact policy_eval raw h hs hm
  rename_i number
  split
  · rename_i high
    rw [(infinity_iff h).mpr ⟨number, high⟩]
    simp only [pattern16, Half.encoding, infinity, Nat.add_zero]
    exact leaf (inf_eval hs)
  rename_i finite
  split
  · rename_i low
    rw [(zero_iff h).mpr low]
    have value : pattern16 (zero v.negative) = sign16 v := by simp [pattern16, Half.encoding, zero, sign16]
    rw [value]
    exact leaf hs
  rename_i nz
  have lo := above_first h (Nat.lt_of_not_ge nz)
  have hi := below_last h (Nat.lt_of_not_ge finite)
  split
  · rename_i normal
    exact leaf (joined_result h hs hi (normal_result h hm normal))
  · rename_i tiny
    have val := tiny_result h hm lo (Nat.lt_of_not_ge tiny)
    apply leaf
    apply joined_result h hs hi
    omega

abbrev narrowing := Vive.Compiler.Correspondence.Conversion.Binary16.narrow

def narrowWord (p : Precision) (raw : Bool) (w : UInt64) := (narrow p raw (Floating.input p w)).toNat

theorem narrow_law (p : Precision) (raw : Bool) : WordLaw (narrowing p raw) (narrowWord p raw) := by
  refine ⟨rfl, rfl, ?_⟩
  intro w
  rw [narrowWord, narrow_bits]
  apply stages_eval (Floating.unpack_valid ..) raw (lower_sign p (.input 0)) (lower_magnitude p (.input 0))

theorem narrow_result (cert : File files name (narrowing p raw)) (w : UInt64) :
    ∃ bits, Narrows p raw (incoming p w) (fields bits) ∧
      Returned cert.translation.selected.graph cert.proc policy mem (extra+cert.spec.program.fuel) w bits.toNat :=
  ⟨_, narrow_spec raw _, cert.returns (narrow_law p raw) w⟩

end ViveProofs.Arithmetic.Binary16
