-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Output.Emitted

/-! Source families determine the inherited slots of the
    procedure table. All ground placements agree on every
    annotation written in the resolved header. -/
namespace ViveProofs.Inference.Bodies.Output
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification)
open Setup (incoming position)

def fields (f : Contract) := f.inputs ++ [f.result]
def signature (f : FunctionType) : Contract := ⟨f.params.toList.map Prod.snd,f.result⟩
def returned (f : CheckedFunction) : Contract := ⟨f.params.toList.map Prod.snd,f.result⟩

theorem fields_inj (eq : fields f = fields g) : f = g := by
  obtain ⟨xs,x⟩ := f
  obtain ⟨ys,y⟩ := g
  have same : xs.length = ys.length := by simpa [fields] using congrArg List.length eq
  obtain ⟨fst,snd⟩ := List.append_inj eq same
  cases fst; cases (List.cons.inj snd).1; rfl

theorem positional (found : w.procedures k = some p) (len : p.inputs.length = t.inputs.length)
    (all : ∀ i ty, (fields t)[i]? = some ty → position (k,i) w = some ty) : w.procedures k = some t := by
  rw [found]
  apply congrArg some
  apply fields_inj
  apply List.ext_getElem
  · simp [fields,len]
  intro i hi hj
  have hit := all i _ (List.getElem?_eq_getElem hj)
  unfold position at hit
  rw [found] at hit
  change (fields p)[i]? = some _ at hit
  simpa [hi] using hit

theorem annotations (p : Headers.Plan) (ρ : Headers.Family) :
    (fields (Setup.ofGround (Headers.ground ρ k p)))[i]? =
      (Headers.annotations p)[i]?.map (fun _ => ρ (k,i)) := by
  unfold fields Setup.ofGround Headers.types Headers.ground Headers.annotations
  dsimp only
  rcases Nat.lt_trichotomy i p.inputs.length with lt | eq | gt
  · simp [List.getElem?_append,lt]
  · subst i; simp
  · have bound : p.inputs.length + 1 ≤ i := by omega
    rw [List.getElem?_eq_none (by simp [bound]),List.getElem?_eq_none (by simp [bound])]
    rfl

theorem slot (s : Headers.Index) (ρ : Headers.Family) (a : Headers.Address) :
    position a (incoming s ρ) = (Headers.slot s a).map (fun _ => ρ a) := by
  obtain ⟨k,i⟩ := a
  simp only [position,incoming,Headers.assignment,Headers.slot]
  cases s k with
  | none => rfl
  | some p => exact annotations p ρ

theorem imported (f : FunctionType) : Headers.annotations (Headers.imported f) = (fields (signature f)).map some := by
  simp only [Headers.annotations,Headers.imported,Headers.importedParameter,fields,signature,List.map_append,
    List.map_cons,List.map_nil,List.map_map,Function.comp_def]
  congr 1
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp

theorem inherited {s : Headers.Index} (row : s k = some (Headers.imported f))
    (h : Headers.Respects s ρ) : (incoming s ρ).procedures k = some (signature f) := by
  let actual := Setup.ofGround (Headers.ground ρ k (Headers.imported f))
  have found : (incoming s ρ).procedures k = some actual := by simp [incoming,Headers.assignment,row,actual]
  refine positional found ?_ ?_
  · simp [actual,Setup.ofGround,Headers.types,Headers.ground,Headers.imported,signature]
  intro i ty hit
  have ann : Headers.slot s (k,i) = some (some ty) := by simp [Headers.slot,row,imported,hit]
  rw [slot,ann]
  exact congrArg some (h _ _ ann)

theorem supplied (supply : Headers.Supplies work env ts answer) (legal : Headers.LegalHeaders work env ext)
    (ann : Setup.Declared (specification work env ts) a t) : answer a t := by
  obtain ⟨checker,_,prep,run⟩ := (Headers.setup_iff work env ext ts).mpr legal
  exact (supply prep run _ _).mp (Setup.annotated prep (Setup.installation (Headers.prepared prep).catalog run) ann)

def Includes (s : Headers.Schema) (answer : Setup.Answer) := ∀ a t, Setup.Declared s a t → answer a t

theorem respects (inc : Includes s answer) (fam : Setup.Extends answer ρ) : Headers.Respects s.plans ρ :=
  fun a t h => fam _ _ (inc a t h)

end ViveProofs.Inference.Bodies.Output
