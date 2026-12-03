-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Source

namespace ViveProofs.Effects
open Vive.Surface

/-- The part of a checked function used to reconstruct its source graph. -/
def bodyView (f : CheckedFunction) := {f with effects := #[], residentSites := {}, residentReturns := {}}

theorem body_fields (eq : bodyView a = bodyView b) : a.decl = b.decl ∧ a.calls = b.calls := by
  have decl := congrArg CheckedFunction.decl eq
  have calls := congrArg CheckedFunction.calls eq
  exact ⟨decl,calls⟩

def SameBodies (a b : CheckedModule) := a.functions.map bodyView = b.functions.map bodyView

namespace SameBodies

theorem symm (h : SameBodies a b) : SameBodies b a := Eq.symm h

theorem trans (h : SameBodies a b) (k : SameBodies b c) : SameBodies a c := Eq.trans h k

theorem member (eq : SameBodies a b) (h : f ∈ a.functions) :
    ∃ g ∈ b.functions, bodyView g = bodyView f := by
  have seen : bodyView f ∈ a.functions.map bodyView := Array.mem_map.mpr ⟨f,h,rfl⟩
  exact Array.mem_map.mp (eq ▸ seen)

theorem call (eq : SameBodies a b) (h : Calls a n target) : Calls b n target := by
  obtain ⟨f,mem,caller,callee⟩ := h
  obtain ⟨g,present,same⟩ := eq.member mem
  have d : g.decl = f.decl := (body_fields same).1
  have cs : g.calls = f.calls := (body_fields same).2
  exact ⟨g,present,by rwa [d],by rwa [cs]⟩

theorem path (eq : SameBodies a b) (h : Path a n target) : Path b n target := by
  induction h with
  | here => exact .here
  | step edge _ ih => exact .step (eq.call edge) ih

theorem absent (eq : SameBodies a b) (apart : Absent a n) : Absent b n := by
  intro g present
  obtain ⟨f,mem,same⟩ := eq.symm.member present
  rw [← (body_fields same).1]
  exact apart f mem

theorem root (eq : SameBodies a b) (h : SourceRoot env a n) : SourceRoot env b n := by
  rcases h with ⟨apart,given⟩ | ⟨f,mem,name,source⟩
  · exact .inl ⟨eq.absent apart,given⟩
  · obtain ⟨g,present,same⟩ := eq.member mem
    have d : g.decl = f.decl := (body_fields same).1
    refine .inr ⟨g,present,by rwa [d],?_⟩
    simpa only [Generation.LocalScope,Declared,Vive.Surface.Effects.annotation,d] using source

theorem required (eq : SameBodies a b) : SourceRequired env a n ↔ SourceRequired env b n := by
  constructor
  · rintro ⟨r,h,s⟩
    exact ⟨r,eq.path h,eq.root s⟩
  · rintro ⟨r,h,s⟩
    exact ⟨r,eq.symm.path h,eq.symm.root s⟩

theorem locations (eq : SameBodies a b) :
    a.functions.toList.map Generation.output = b.functions.toList.map Generation.output := by
  have seen := congrArg (fun fs => fs.toList.map Generation.output) eq
  simp only [Array.toList_map,List.map_map] at seen
  exact seen

theorem covered (eq : SameBodies a b) (h : ∀ f ∈ a.functions, Generation.CallsCovered f) (mem : g ∈ b.functions) :
    Generation.CallsCovered g := by
  obtain ⟨f,found,same⟩ := eq.symm.member mem
  change Generation.CallsCovered (bodyView g)
  rw [← same]
  exact h f found

end SameBodies

theorem admitted_bodies (ok : Vive.Surface.Effects.check m pub = .ok out) : SameBodies m out := by
  unfold SameBodies
  rw [(check_success.mp ok).2]
  have same : bodyView ∘ reported m = bodyView := by
    funext f
    unfold Function.comp reported
    split <;> rfl
  simp [publication,Array.map_map,same]

private theorem report_rest {sigs : Signatures} (m : CheckedModule) (fs : List CheckedFunction)
    (apart : ∀ f ∈ fs, f.decl.name.text ≠ n) :
    (fs.foldl (report m) sigs)[n]? = sigs[n]? := by
  induction fs generalizing sigs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.foldl_cons,ih (fun x mem => apart x (.tail _ mem))]
    unfold report
    split <;> simp [Std.HashMap.getElem?_modify,apart f (.head _)]

theorem reported_external (ok : Vive.Surface.Effects.check m pub = .ok out) (apart : Absent m n) :
    out.types.signatures[n]? = m.types.signatures[n]? := by
  rw [(check_success.mp ok).2]
  change (m.functions.foldl (report m) m.types.signatures)[n]? = _
  rw [← Array.foldl_toList]
  exact report_rest _ _ (by simpa [Absent] using apart)

/-- Only names missing from the local bodies depend on the entering signatures. -/
theorem external_agreement (env other : TypeEnv) (m : CheckedModule)
    (match_ : ∀ n, Absent m n → env.signatures[n]? = other.signatures[n]?) :
    SourceRequired env m n ↔ SourceRequired other m n := by
  have import_ (k) : Imported env m k ↔ Imported other m k := by
    unfold Imported
    apply and_congr_right
    intro apart
    unfold Grants
    rw [match_ k apart]
  simp only [SourceRequired,SourceRoot,import_]

end ViveProofs.Effects
