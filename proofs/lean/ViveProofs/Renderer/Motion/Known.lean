-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Known
import ViveProofs.Renderer.Ordered.Test

/-! A fixed-value memo records a readable word. Its equality
    test selects the true edge whenever its condition is tested. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {n : Need} {a : Address} {s : Store} {f : Fragment}

theorem fixed_cell (x : Fixed) : Stored a s x.memo ↔ s (a x.key) = some (cell x.word) := by
  constructor
  · rintro ⟨_,v,at_,val⟩
    change (literal x.word).eval (get a s) = some (Words.number v) at val
    rw [constant] at val
    have eq : x.word = v := UInt64.toNat_inj.mp (Int.ofNat_inj.mp (congrArg Number.val (Option.some.inj val)))
    exact eq.symm ▸ at_
  · intro hit
    refine ⟨?_,_,hit,constant _⟩
    intro p h
    cases h

theorem knows (facts : Facts n a s) (test : n.knows e) : Test (get a s) e true := by
  have h : (Fixed.read e).isSome := by
    cases found : Fixed.read e <;> simp [Need.knows,Fixed.claim,found] at test ⊢
  obtain ⟨⟨w,eq⟩,read⟩ := Option.isSome_iff_exists.mp h
  have mem : w.memo ∈ n.saved := by simpa [Need.knows,Fixed.claim,read] using test
  have stored := (fixed_cell w).mp (facts.saved _ mem)
  rw [←eq]
  have value := Words.cmp .eq (load stored) (constant (env := get a s) w.word)
  simpa only [Vive.Core.IR.Cmp.eval,beq_self_eq_true] using value

theorem feasible (facts : Facts n a s) (ran : f.exec a s = some out) : ¬n.rejects (.transfer f) out.label := by
  intro no
  unfold Need.rejects at no
  split at no <;> try contradiction
  rename_i t yes back eq
  cases Block.transfer.inj eq
  obtain ⟨test,unlike⟩ := Bool.and_eq_true_iff.mp no
  have result := Ordered.choose (yes := yes) (no := back) (knows facts test)
  have same := Option.some.inj (result.symm.trans ran)
  cases same
  simp at unlike

theorem fixed_test (facts : Facts n a s) : (n.checked want f).exec a s = f.exec a s := by
  unfold Need.checked
  split <;> try rfl
  split <;> try rfl
  exact Ordered.choose (knows facts ‹_›)

end ViveProofs.Renderer.Motion
