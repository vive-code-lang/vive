-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Prototypes.Selection
import ViveProofs.Effects.Package.Physical.Local
import ViveProofs.Parser.Frames.ValueDecl

/-! Supplementary Core-call declarations contain frame bodies.
    Every forwarding request in a bundle is in its authored part. -/
namespace ViveProofs.Effects.Package.Claims
open Vive.Surface Vive.Surface.Package
open Physical (Target)

def Framed (d : Decl) := ∃ f p ls, d.value = .function f ∧ f.body = .framed p ls

theorem Framed.plain (src : Framed d) (req : Target d k) : False := by
  obtain ⟨fn,_,_,decl,body⟩ := src
  simp [Target,decl,body] at req

theorem frame_value (call : valueSignature? unit = some d) : Framed d := by
  obtain ⟨p,s,_,_,_,form⟩ := (ViveProofs.Parser.Frames.value_iff (v := (d.name,d.value))).mp ⟨d,call,rfl⟩
  have val := congrArg Prod.snd form
  exact ⟨_,p,unit.body,val.symm,rfl⟩

abbrev Imports := Array (Decl × String)

def Frames (xs : Imports) := ∀ x ∈ xs, Framed x.1

theorem Frames.push (all_ : Frames xs) (proof : Framed (item : Decl × String).1) : Frames (xs.push item) := by
  intro x hit
  rcases Array.mem_push.mp hit with old|rfl
  · exact all_ x old
  · exact proof

private theorem loop {act : String → Imports → Id (ForInStep Imports)} {xs : List String} (ok : Frames state)
    (step : ∀ n prev, Frames prev → ∃ out, act n prev = .yield out ∧ Frames out) : Frames (Id.run (forIn xs state act)) := by
  induction xs generalizing state with
  | nil => exact ok
  | cons x xs ih =>
    obtain ⟨_,eq,holds⟩ := step x state ok
    rw [List.forIn_cons,eq]
    exact ih holds

theorem frame_imports : Frames (valueImports ctx units lookup_) := by
  unfold valueImports
  dsimp only [Id.run,bind,pure]
  rw [Std.HashSet.forIn_eq_forIn_toList]
  apply loop (state := #[]) (by simp [Frames])
  intro n prev valid
  dsimp only
  repeat' first | split | exact ⟨prev,rfl,valid⟩
  rename_i d proof
  refine ⟨_,rfl,valid.push ?_⟩
  change Framed d
  exact frame_value proof

theorem authored_alias {scope : LocalUnits.FileScope} (has : d ∈ (LocalUnits.bundle (Prototypes.bodies m src) (scope.imports src env deps)).declarations)
    (claim : Target d k) : d ∈ src.declarations := by
  rcases Array.mem_append.mp has with here|extra
  · exact (Prototypes.mem_body.mp here).1
  obtain ⟨row,mem,rfl⟩ := Array.mem_map.mp extra
  exact ((frame_imports _ mem).plain claim).elim

end ViveProofs.Effects.Package.Claims
