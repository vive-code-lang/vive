-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Binding
import ViveProofs.Inference.Origins.Loop
import ViveProofs.Inference.Origins.Expression
import Vive.Surface.Elaboration.Expressions

/-! A matched payload introduces its written binders in order, skipping anonymous fields. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

theorem zipped {ts : Array Token} {ys : Array α} {f : Token × α → Unit → Solve (ForInStep Unit)}
    (len : ts.size = ys.size) (item : ∀ t ∈ ts, ∀ y bs, Continues r bs (push bs t) (f (t,y) ())) :
    Achieves r bs (extended bs ts) (forIn (ts.zip ys) () f) := by
  have eq : (ts.zip ys).toList.map Prod.fst = ts.toList := by
    rw [Array.toList_zip]
    exact List.map_fst_zip (Nat.le_of_eq len)
  unfold extended
  rw [←eq,List.foldl_map]
  apply loop (needs := fun _ _ => True) (universal _ (by simp))
  rintro ⟨t,y⟩ mem ⟨⟩ scope _
  apply item
  apply Array.mem_toList.mp
  rw [←eq]
  exact List.mem_map.mpr ⟨(t,y),Array.mem_toList.mpr mem,rfl⟩

theorem rejected {op : α → Solve (ForInStep β)} : Continues r bs env (atSite s code msg >>= op) := by
  intro _ _ _ bad; cases bad

theorem named {t : Token} (src : introduces r t) : Continues r bs (t :: bs) (do
    Elaboration.bind t (← fresh (some ty))
    return .yield ()) := by
  apply proceed (fresh_ok _)
  intro v
  apply proceed (bind_at src)
  intro _
  exact yield_ok ()

theorem pattern {tag : Token} (orig : declaredNames r names) :
    Achieves r bs (extended bs names) (bindOutcomeFields tag names v) := by
  unfold bindOutcomeFields
  apply sequence (mid := bs) Relates.get
  intro q
  dsimp only
  split
  · rename_i name fields _
    split
    · exact reject
    · rename_i len
      have eq : fields.size = names.size := by simpa using len
      simp only [pure_bind,bind_pure]
      apply sequence (mid := extended bs names)
      case f => intro _; exact Relates.pure _
      apply zipped eq.symm
      intro t mem ty env
      by_cases ignored : t.text = "_"
      · simp only [push,ignored,beq_self_eq_true,↓reduceIte]
        split
        · exact rejected
        · exact yield_ok ()
      · simp only [push,beq_iff_eq,ignored,↓reduceIte]
        exact named (orig t mem ignored)
  · exact failure ..

end ViveProofs.Inference.Origins
