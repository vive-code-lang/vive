-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Values

/-! Nested branches, loop indices and matched fields extend precisely the appropriate lexical scope. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

private theorem enclosed_child {visit : Visit} (h : Covers r bs st) (ih : Smaller r st visit) {body}
    (lt : sizeOf body < sizeOf st) (mem : (bs,body) ∈ scopes bs st) : Checks r bs (nested (visit body)) :=
  enclosed (ih _ lt bs (h.child mem))

theorem loop_body {visit : Visit} (h : Covers r bs (.loop e body)) (ih : Smaller r (.loop e body) visit) :
    Checks r bs (nested (visit body)) := enclosed_child h ih (by simp;omega) (by simp [scopes])

theorem failure_body {visit : Visit} (h : Covers r bs (.patternBind tag names e fail)) (ih : Smaller r (.patternBind tag names e fail) visit) :
    Checks r bs (nested (visit fail)) := enclosed_child h ih (by simp;omega) (by simp [scopes])

theorem count_body {visit : Visit} (h : Covers r bs (.count t e body)) (ih : Smaller r (.count t e body) visit) :
    Checks r bs (nested (do Elaboration.bind t v true; visit body)) := by
  have edge := h.decl (t := t) (by simp [declarations])
  have sub := h.child (env := t :: bs) (body := body) (by simp [scopes])
  exact enclosed (sequence (bind_at edge) (fun _ => ih _ (by simp;omega) _ sub))

theorem branch_body {visit : Visit} (h : Covers r bs (.branch e a b)) (ih : Smaller r (.branch e a b) visit)
    (arm : {x // x ∈ #[a,b]}) : Checks r bs (nested (visit arm.val)) := by
  obtain ⟨body,mem⟩ := arm
  simp at mem
  rcases mem with rfl | rfl <;> exact enclosed_child h ih (by simp;omega) (by simp [scopes])

theorem match_body {visit : Visit} (h : Covers r bs (.matchValue keyword e arms)) (ih : Smaller r (.matchValue keyword e arms) visit)
    (arm : {x // x ∈ arms}) : Checks r bs (nested (do
      bindOutcomeFields arm.val.1 arm.val.2.1 ty
      visit arm.val.2.2)) := by
  obtain ⟨⟨tag,names,body⟩,mem⟩ := arm
  have names_ : declaredNames r names := by
    intro t has ne
    apply h.decl
    apply List.mem_flatMap.mpr
    exact ⟨(tag,names,body),Array.mem_toList.mpr mem,by simp [namedBindings,has,ne]⟩
  have sub : Whole r (extended bs names) body.toList := by
    apply h.child
    exact List.mem_map.mpr ⟨(tag,names,body),Array.mem_toList.mpr mem,rfl⟩
  have bound : sizeOf body < sizeOf (Stmt.matchValue keyword e arms) := by
    have lt := Array.sizeOf_lt_of_mem mem
    simp at lt ⊢;omega
  exact enclosed (sequence (pattern names_) (fun _ => ih _ bound _ sub))

theorem field_bindings {names : Array Token} {fields : Array (String × Ty)} (h : declaredNames r names) (len : fields.size = names.size) :
    Achieves r bs (extended bs names) (forIn (names.zip fields) () (fun (name,(_,f)) _ => do
      if name.text != "_" then Elaboration.bind name (← fresh (some f))
      return .yield ())) := by
  apply zipped len.symm
  rintro t mem ⟨id,ty⟩ scope
  by_cases ne : t.text = "_"
  · simp [push,ne]
    exact yield_ok ()
  · simp [push,ne]
    exact named (h t mem ne)

end ViveProofs.Inference.Origins
