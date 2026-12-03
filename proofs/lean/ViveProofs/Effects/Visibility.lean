-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Resolve
import Vive.Core.Result
import ViveProofs.Effects.Spawn

/-! Keep the original visibility of a declaration while linking its body. -/
namespace ViveProofs.Effects.Visibility
open Vive.Surface
open Vive.Core.Result (bind_ok)

def Exports (names : Resolve.Names) (module_ : String) (d : Decl) (n : String) :=
  d.isPublic ∧ ∃ t ∈ Resolve.members d, names.canonical module_ t.text (Resolve.isType d.value) = n

def SourceExports (names : Resolve.Names) (u : UnitSource) (n : String) :=
  ∃ d ∈ u.parsed.declarations, Exports names u.parsed.name.text d n

def Public (g : ModuleGraph) (n : String) :=
  ∃ u ∈ g.modules, SourceExports (Resolve.Names.collect g) u n

private theorem collects {α β : Type} {step : β → α → Except String β} {xs : Array α} {first last : β}
    (p : β → Prop) (adds : α → Prop) (ran : xs.foldlM step first = .ok last)
    (h : ∀ before item after, step before item = .ok after → (p after ↔ p before ∨ adds item)) :
    p last ↔ p first ∨ ∃ x ∈ xs, adds x := by
  rw [←Array.foldlM_toList] at ran
  simp only [←Array.mem_toList]
  generalize xs.toList = ys at *
  induction ys generalizing first with
  | nil => cases Except.ok.inj ran; simp
  | cons x ys ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨_,act,ran⟩ := bind_ok ran
    rw [ih ran,h _ _ _ act]
    simp [or_assoc]

private def holds (n : String) (s : Resolve.Collected) := n ∈ s.linked.publicDeclarations

private theorem names (names : Resolve.Names) (u : UnitSource) (d : Decl) :
    holds n ((Resolve.members d).foldl (Resolve.collectName names owner u d renamed) state) ↔
      holds n state ∨ Exports names u.parsed.name.text d n := by
  let publicName (t : Token) := d.isPublic ∧ names.canonical u.parsed.name.text t.text (Resolve.isType d.value) = n
  have each (s : Resolve.Collected) (t : Token) :
      holds n (Resolve.collectName names owner u d renamed s t) ↔ holds n s ∨ publicName t := by
    unfold holds Resolve.collectName publicName
    cases d.isPublic <;> simp [Std.HashSet.mem_insert,or_comm]
  rw [←Array.foldl_toList, accumulates _ _ _ each]
  cases vis : d.isPublic <;> simp [publicName,Exports,vis]

private theorem decl (ok : Resolve.collectDeclaration ns owner u before d = .ok after) :
    holds n after.1 ↔ holds n before.1 ∨ Exports ns u.parsed.name.text d n := by
  unfold Resolve.collectDeclaration at ok
  dsimp only at ok
  split at ok <;> obtain ⟨renamed,_,ok⟩ := bind_ok ok
  all_goals
    split at ok
    all_goals
      first | obtain ⟨forwards,_,ok⟩ := bind_ok ok | (split at ok <;> obtain ⟨forwards,_,ok⟩ := bind_ok ok)
      all_goals
        cases Except.ok.inj ok
        exact names ns u d

private theorem unit (ok : Resolve.collectUnit ns before u = .ok after) :
    holds n after ↔ holds n before ∨ SourceExports ns u n := by
  unfold Resolve.collectUnit at ok
  obtain ⟨⟨state,ds⟩,fold,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  exact collects (fun acc => holds n acc.1) _ fold (fun _ _ _ h => decl h)

private theorem collected (ok : g.modules.foldlM (Resolve.collectUnit (Resolve.Names.collect g)) {} = .ok state) :
    holds n state ↔ Public g n := by
  have h := collects (holds n) _ ok (fun _ _ _ result => unit result)
  simpa [holds,Public] using h

/-- The original declarations, across all imports, determine exactly the set
    of public symbols passed to the effect checker. This holds even after
    the linker marks imported worker definitions private. -/
theorem public_iff (linked : linkGraph g lib = .ok out) :
    n ∈ out.publicDeclarations ↔ Public g n := by
  unfold linkGraph at linked
  obtain ⟨_,_,linked⟩ := bind_ok linked
  obtain ⟨⟨result,all,forwards⟩,made,linked⟩ := bind_ok linked
  have present := collected (n := n) made
  dsimp only at linked
  split at linked
  · cases Except.ok.inj linked; exact present
  · obtain ⟨_,_,linked⟩ := bind_ok linked
    obtain ⟨_,_,linked⟩ := bind_ok linked
    obtain ⟨_,_,linked⟩ := bind_ok linked
    cases Except.ok.inj linked
    exact present

end ViveProofs.Effects.Visibility
