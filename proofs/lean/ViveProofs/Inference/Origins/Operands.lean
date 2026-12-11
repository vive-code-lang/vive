-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Calls
import ViveProofs.Inference.Origins.Patterns

/-! An outcome arm sees its payload declarations in order and leaves the enclosing lexical scope intact. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open Unification

@[lexical_origin_steps] theorem matchArmAnchor_ok (names e) : Checks r bs (matchArmAnchor names e) := by
  unfold matchArmAnchor
  keeps_origins

@[lexical_origin_steps] theorem matchResultAnchor_ok (t ty arms) : Checks r bs (matchResultAnchor t ty arms) := by
  unfold matchResultAnchor
  keeps_origins

@[lexical_origin_steps] theorem projected_ok (e expected v) : Checks r bs (projected e expected v) := by
  unfold projected
  keeps_origins

theorem index_ok (e) {value} (h : Checks r bs value) : Checks r bs (indexValue e value) := by
  unfold indexValue
  keeps_origins

theorem window_ok (env e) {value} (h : Checks r bs value) : Checks r bs (windowBound env e value) := by
  unfold windowBound
  keeps_origins

theorem arm_ok {arms : Array (Token × Array Token × Token × Expr)} (v : Var) (ty : Ty)
    (all : All r bs (.matchValue key e arms)) (arm : {x // x ∈ arms})
    (ih : ∀ result tag names marker e, (tag,names,marker,e) ∈ arms →
      ∀ bs, All r bs e → Checks r bs (Elaboration.expression e (some result))) :
    Checks r bs (nested (do
      bindOutcomeFields arm.val.1 arm.val.2.1 ty
      discard <| expression arm.val.2.2.2 (some v)
      stored arm.val.2.2.2
      return false)) := by
  obtain ⟨⟨tag,names,marker,e⟩,mem⟩ := arm
  have prefix_ := pattern (tag := tag) (v := ty) (bs := bs) (all.binders mem)
  have body := ih v _ _ _ _ mem _ (all.arm mem)
  apply enclosed (stop := extended bs names)
  apply sequence prefix_
  intro _
  keeps_origins

end ViveProofs.Inference.Origins
