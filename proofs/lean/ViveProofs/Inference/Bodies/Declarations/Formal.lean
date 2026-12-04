-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Calls

/-! The lexical names of an installed parameter list are exactly
    the names of its ground source header. Accepting the labels
    is independent of their ground types. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

def bindings (ps : List (String × Ty)) (ns : Names) := ps.foldl (fun ns p => Discovery.bindName ns p.1 p.2) ns

theorem install_locals (w : World) (n : String) (t : Ty) (idx : Bool) :
    (Blocks.install w n t idx).locals = Discovery.bindName w.locals n t := by
  funext k
  simp [Blocks.install,Discovery.bindName]

theorem parameters (ps : List (String × Ty)) (h : Group.Parameters w (ps.map Prod.fst) (ps.map Prod.snd) after) :
    after.locals = bindings ps w.locals ∧ after.procedures = w.procedures := by
  induction ps generalizing w with
  | nil => cases h; exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨_,tail⟩ := Group.cons.mp h
    obtain ⟨names,table⟩ := ih tail
    rw [install_locals] at names
    exact ⟨names,table⟩

def SameKeys (w v : World) := v.introduced = w.introduced ∧ v.indices = w.indices ∧ v.depth = w.depth

theorem SameKeys.initial (w v : World) : SameKeys (Group.initial w) (Group.initial v) := ⟨rfl,rfl,rfl⟩

theorem SameKeys.install (same : SameKeys w v) (name : String) (t u : Ty) (idx := false) :
    SameKeys (Blocks.install w name t idx) (Blocks.install v name u idx) := by
  simp [SameKeys,Blocks.install,same.1,same.2.1,same.2.2]

theorem relocate (params : Group.Parameters w ns ts out) (same : SameKeys w v) (len : ns.length = types.length) :
    ∃ after, Group.Parameters v ns types after ∧ SameKeys out after := by
  induction params generalizing v types with
  | nil =>
    cases types
    · exact ⟨v,.nil,same⟩
    · simp at len
  | cons fresh_ rest ih =>
    cases types with
    | nil => simp at len
    | cons t types =>
      obtain ⟨a,p,k⟩ := ih (same.install _ _ t) (by simpa using len)
      exact ⟨a,.cons (by rw [same.1]; exact fresh_) p,k⟩

theorem names (w : Work) (env : TypeEnv) (ρ : Headers.Family) :
    (Headers.ground ρ w.decl.name.text (Headers.source env w)).params.map Prod.fst = Group.names w := by
  apply List.ext_getElem
  · simp [Headers.ground,Headers.source,Group.names]
  intro i hi hj
  simp [Headers.ground,Headers.source,Group.names,Headers.sourceParameter]

theorem initial {g : Headers.Ground} (params : Group.Parameters (Group.initial w) (g.params.map Prod.fst) (Headers.types g) locals) :
    locals.locals = Headers.lexical g ∧ locals.procedures = w.procedures := parameters g.params params

end ViveProofs.Inference.Bodies.Declarations
