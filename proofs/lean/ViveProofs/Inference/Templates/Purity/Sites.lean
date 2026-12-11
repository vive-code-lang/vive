-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Purity.Program
import ViveProofs.Effects.Generation.Prepared

/-! Follow actual procedure annotations in the emitted expression
    tables. A path from a worker or an ordinary helper of an
    exported scheme always resolves to an admitted procedure,
    whose source body has no lexical task scope. -/

namespace ViveProofs.Inference.Templates.Purity

open Vive.Surface Vive.Surface.Elaboration

open Elaboration.Templates (checkedIndex)
open ViveProofs.Effects.Generation (Seeded LocalScope check_prepared)

theorem member {fs : Array CheckedFunction} {k : String} (hit : (checkedIndex fs)[k]? = some f) :
    f ∈ fs ∧ f.decl.name.text = k := by
  let contains (m : CallClosure.Index CheckedFunction) := m[k]? = some f → f ∈ fs ∧ f.decl.name.text = k
  suffices contains (checkedIndex fs) from this hit
  unfold checkedIndex
  rw [← Array.foldl_toList]
  apply List.foldlRecOn (motive := contains)
  · simp [contains]
  intro m old g seen lookup
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq] at lookup
  split at lookup
  · cases Option.some.inj lookup
    exact ⟨Array.mem_toList.mp seen,by assumption⟩
  · exact old lookup

def Targets (f : CheckedFunction) (n : String) :=
  ∃ pos : Nat × Nat, ∃ info, f.exprs[pos]? = some info ∧ info.call = some (.procedure n)

inductive Trail (out : CheckedModule) (ts : Table) (pub : Visible) : String → Prop where
  | worker (known : n ∈ out.instances) : Trail out ts pub n
  | helper (exposed : Helpers out.types ts pub n) : Trail out ts pub n
  | call (from_ : Trail out ts pub k) (source : (checkedIndex out.functions)[k]? = some f)
      (edge : Targets f n) : Trail out ts pub n

theorem Trail.exported (exports : Exports out.types ts pub out.numericSchemes) (mem : s ∈ out.numericSchemes)
    (uses : k ∈ s.calls) (ordinary : k ∉ ts) : Trail out ts pub k := by
  obtain ⟨n,t,hit,visible,_,_,refs⟩ := (exports.contains s).mp mem
  have has : ts[n]?.isSome := by simp [hit]
  exact .helper ⟨n,t,.root ⟨by simpa using has,visible⟩ (by simp),hit,⟨_,refs,uses⟩,ordinary⟩

theorem Trail.checked (h : Trail out ts pub k) (seeded : ∀ f ∈ out.functions, Seeded f) :
    let g := checked out.types out.functions none none
    Reach g (· ∈ out.instances) k ∨ Reach g (Helpers out.types ts pub) k := by
  induction h with
  | worker hit => exact .inl (.root hit (by simp))
  | helper uses => exact .inr (.root uses (by simp))
  | call _ source edge ih =>
    obtain ⟨pos,info,hit,annotated⟩ := edge
    have present := (seeded _ (member source).1).covered pos _ (by rw [hit]; exact congrArg some annotated)
    rcases ih with h | h
    · exact .inl (.follow h source present (by simp))
    · exact .inr (.follow h source present (by simp))

theorem checkPrepared_reachable (ok : checkPrepared src env ext pub = .ok out)
    (path : Trail out (schemes env src) pub n) :
    ∃ f ∈ out.functions, f.decl.name.text = n ∧ (checkedIndex out.functions)[n]? = some f ∧
      Admissible out.types none none f ∧ ¬LocalScope f := by
  have all := (check_prepared ok).1.seeded
  have ⟨workers,helpers⟩ := checkPrepared_valid ok
  obtain ⟨f,hit,good⟩ := (path.checked all).elim (workers n) (helpers n)
  obtain ⟨mem,name⟩ := member hit
  refine ⟨f,mem,name,hit,good,?_⟩
  obtain ⟨_,_,_,_,row,_⟩ := good
  rw [← (all _ mem).task,row]
  simp

end ViveProofs.Inference.Templates.Purity
