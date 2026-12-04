-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Permutation.Parts

/-! Selection within a procedure depends on the
    family of all raw group worlds. The selected
    joint judgment can then be read by declaration
    with its own operand positions. -/
namespace ViveProofs.Inference.Bodies.Conversions.Permutation
open Vive.Surface Vive.Surface.Elaboration Unification

open Groups (Law Raw Joint language)

def Total (base : World → Prop) (rule : Law) (ws : List Work) (w : World) := base w ∧ each rule ws w

theorem raw_iff : Raw base (language rule ws) = Total base rule ws := by
  funext w
  simp only [Raw,language,Groups.all,Total,each]

def chosenRule (base : World → Prop) (rule : Law) (ws : List Work) := chosen (Total base rule ws) rule

theorem Regular.chosen (reg : Regular rule) : Regular (chosen p rule) := ⟨fun h k => reg.size h.1 k.1⟩

theorem Regular.screened (reg : Regular rule) : Regular (chosenRule base rule ws) := reg.chosen

theorem raw_pool : possible base (language rule ws) = pool (Total base rule ws) rule ws := by
  funext hs
  apply propext
  constructor
  · rintro ⟨w,_,ds,prior,j⟩
    exact ⟨w,ds,⟨prior,Groups.all.mp ⟨hs,ds,j⟩⟩,j⟩
  · rintro ⟨w,ds,⟨prior,_⟩,j⟩;exact ⟨w,(),ds,prior,j⟩

def Uses (rule : Law) (w : World) (ws : List Work) (ds : List Demand) := ∃ hs, Joint rule w ws hs ds
def Body (rule : Law) (a : Work) (w : World) (ds : List Demand) := ∃ hs, rule a w hs ds

theorem start : Uses rule w [] ds ↔ ds = [] := by simp [Uses,Groups.empty]

theorem next : Uses rule w (a::ws) ds ↔ ∃ xs ys, Body rule a w xs ∧ Uses rule w ws ys ∧ ds = xs ++ ys := by
  constructor
  · rintro ⟨_,h⟩
    cases h with | cons x y => exact ⟨_,_,⟨_,x⟩,⟨_,y⟩,rfl⟩
  · rintro ⟨_,_,⟨_,x⟩,⟨_,y⟩,rfl⟩;exact ⟨_,.cons x y⟩

theorem selected (reg : Regular rule) :
    resolved base (language rule ws) w () ds ↔ Uses (chosenRule base rule ws) w ws ds := by
  have cover : covered (Total base rule ws) rule ws := fun _ h => h.2
  unfold resolved Uses chosenRule
  rw [raw_pool]
  exact exists_congr fun _ => (parts cover reg).symm

theorem total_iff : Total base rule ws w ↔ base w ∧ ∃ ds, Uses rule w ws ds := by
  rw [←raw_iff]
  exact and_congr_right (fun _ => exists_comm)

theorem typed_iff (reg : Regular rule) : Groups.Typed base (language rule ws) = Total base (chosenRule base rule ws) ws := by
  funext w
  rw [total_iff]
  exact propext (and_congr_right (fun _ => exists_congr fun _ => selected reg))

def Signature (base : World → Prop) (rule : Law) (ws : List Work) (env : TypeEnv) :=
  PrincipalType base (fun w (_ : Unit) => Uses rule w ws) env ()

theorem valid_iff (reg : Regular rule) :
    Groups.Admissible base (language rule ws) env ↔ Signature base (chosenRule base rule ws) ws env := by
  have eq : resolved base (language rule ws) = (fun w (_ : Unit) => Uses (chosenRule base rule ws) w ws) := by
    funext w ⟨⟩ ds
    exact propext (selected reg)
  unfold Groups.Admissible Principal
  rw [eq]; rfl

end ViveProofs.Inference.Bodies.Conversions.Permutation
