-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Publication

/-!
# Lifetime of a publication

A valid counter ranges from zero through seven. Exactly the empty
counter has no first pointer. The first successful publication
signals the waiter, and every later publication preserves that pointer.
-/
namespace Vive.C.Service.Runtime

namespace Publication
variable {f z : Frame}

structure Valid (p : Publication) : Prop where
  bound : p.count ≤ 7
  empty : p.count = 0 ↔ p.first = none

def Stable (s t : Publication) := ∀ n, s.first = some n → t.first = some n

theorem initially : Valid {} := ⟨by decide,Iff.intro (fun _ => rfl) (fun _ => rfl)⟩

theorem publishing (hit : publish f = .ok (.returned b z)) :
    (b = some false ∧ 7 ≤ f.publication.count ∧ z.publication = f.publication ∧ z.wakes = f.wakes) ∨
    (b = some true ∧ f.publication.count < 7 ∧ z.publication.count = f.publication.count+1 ∧
      if f.publication.count = 0 then
        z.publication.first = some f.args.decimal ∧ z.wakes = f.wakes ++ [Wake.mk .publication false]
      else z.publication.first = f.publication.first ∧ z.wakes = f.wakes) := by
  by_cases room : f.publication.count < 7
  · by_cases first : f.publication.count = 0 <;> simp [publish,room,first] at hit <;>
      obtain ⟨rfl,rfl⟩ := hit <;> simp [room,first,Frame.wake]
  · simp [publish,room] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact .inl ⟨rfl,by omega,rfl,rfl⟩

theorem advance (valid : Valid f.publication) (hit : publish f = .ok (.returned b z)) :
    Valid z.publication ∧ Stable f.publication z.publication := by
  rcases publishing hit with ⟨_,_,eq,_⟩ | ⟨_,room,size,first⟩
  · rw [eq]
    exact ⟨valid,fun _ x => x⟩
  · have occupied : z.publication.first ≠ none := by
      split at first
      · simp [first.1]
      · rw [first.1]
        intro none_
        have zero := valid.empty.mpr none_
        contradiction
    refine ⟨⟨by omega,⟨fun h => by omega,fun h => (occupied h).elim⟩⟩,?_⟩
    intro n old
    split at first
    · rename_i zero
      rw [valid.empty.mp zero] at old
      cases old
    · rw [first.1,old]

theorem acquired (hit : acquire f = .ok (.returned b z)) :
    ∃ value, f.publication.first = some value ∧ z = f ∧ b = some true := by
  cases h : f.publication.first <;> simp [acquire,h] at hit
  exact ⟨_,rfl,hit.2.symm,hit.1.symm⟩
end Publication

end Vive.C.Service.Runtime
