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

private abbrev Query := Std.HashSet String → Std.HashMap String String → Prop

private def read (test : Query) (s : Resolve.Collected) := test s.linked.publicDeclarations s.linked.publicNames

private theorem linked_members {test : Query} {add : UnitSource → Decl → Prop}
    (linked : linkGraph g lib = .ok out) (empty : ¬test {} {})
    (member : ∀ owner u d renamed s,
      read test ((Resolve.members d).foldl (Resolve.collectName (Resolve.Names.collect g) owner u d renamed) s) ↔
        read test s ∨ add u d) :
    test out.publicDeclarations out.publicNames ↔ ∃ u ∈ g.modules, ∃ d ∈ u.parsed.declarations, add u d := by
  let ns := Resolve.Names.collect g
  let contributes := fun (u : UnitSource) => ∃ d ∈ u.parsed.declarations, add u d
  have decl {owner u before d after} (ok : Resolve.collectDeclaration ns owner u before d = .ok after) :
      read test after.1 ↔ read test before.1 ∨ add u d := by
    unfold Resolve.collectDeclaration at ok
    dsimp only at ok
    split at ok <;> obtain ⟨r,_,ok⟩ := bind_ok ok
    all_goals split at ok <;> cases ok <;> exact member _ _ _ _ _
  have unit {before u after} (ok : Resolve.collectUnit ns before u = .ok after) :
      read test after ↔ read test before ∨ contributes u := by
    unfold Resolve.collectUnit at ok
    obtain ⟨⟨state,ds⟩,fold,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    exact collects (fun acc => read test acc.1) _ fold (fun _ _ _ h => decl h)
  unfold linkGraph at linked
  obtain ⟨_,_,linked⟩ := bind_ok linked
  obtain ⟨⟨result,all,forwards⟩,made,linked⟩ := bind_ok linked
  have public_ := collects (read test) contributes made (fun _ _ _ h => unit h)
  simp only [read,empty,false_or] at public_
  dsimp only at linked
  split at linked
  · cases Except.ok.inj linked; exact public_
  · obtain ⟨_,_,linked⟩ := bind_ok linked
    obtain ⟨_,_,linked⟩ := bind_ok linked
    obtain ⟨_,_,linked⟩ := bind_ok linked
    cases Except.ok.inj linked
    exact public_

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

/-- The original declarations, across all imports, determine exactly the set
    of public symbols passed to the effect checker. This holds even after
    the linker marks imported worker definitions private. -/
theorem public_iff (linked : linkGraph g lib = .ok out) :
    n ∈ out.publicDeclarations ↔ Public g n :=
  linked_members (test := fun exports _ => n ∈ exports) linked (by simp)
    (fun _ _ _ _ _ => names _ _ _)

def eligible (root : String) (u : UnitSource) (d : Decl) :=
  d.isPublic && u.parsed.name.text == root && !Resolve.isType d.value

def Exposed (root : String) (u : UnitSource) (d : Decl) (n : String) :=
  eligible root u d ∧ ∃ t ∈ Resolve.members d, t.text = n

def PublicRoot (g : ModuleGraph) (n : String) := ∃ u ∈ g.modules, ∃ d ∈ u.parsed.declarations, Exposed g.root u d n

private def rootName (ns : Resolve.Names) (n : String) (s : Resolve.Collected) :=
  s.linked.publicNames[n]? = some (ns.canonical ns.root n false)

private theorem roots (ns : Resolve.Names) (u : UnitSource) (d : Decl) :
    rootName ns n ((Resolve.members d).foldl (Resolve.collectName ns owner u d renamed) state) ↔
      rootName ns n state ∨ Exposed ns.root u d n := by
  let inserts := fun (t : Token) => eligible ns.root u d ∧ t.text = n
  have each (s : Resolve.Collected) (t : Token) :
      rootName ns n (Resolve.collectName ns owner u d renamed s t) ↔ rootName ns n s ∨ inserts t := by
    unfold rootName Resolve.collectName
    dsimp only
    by_cases guard : eligible ns.root u d
    · have attrs : (d.isPublic ∧ u.parsed.name.text = ns.root) ∧ Resolve.isType d.value = false := by
        simpa [eligible] using guard
      by_cases eq : t.text = n <;> simp [attrs,eq,Std.HashMap.getElem?_insert,inserts,guard]
    · unfold eligible at guard
      simp only [guard,if_neg]
      simp [inserts,eligible,guard]
  rw [←Array.foldl_toList,accumulates _ _ _ each]
  cases e : eligible ns.root u d <;> simp [Exposed,inserts,e]

/-- Root exports map the local spelling to its canonical symbol. -/
theorem root_iff (linked : linkGraph g lib = .ok out) :
    out.publicNames[n]? = some ((Resolve.Names.collect g).canonical g.root n false) ↔ PublicRoot g n :=
  linked_members (test := fun _ locals => locals[n]? = some ((Resolve.Names.collect g).canonical g.root n false))
    linked (by simp) (fun _ _ _ _ _ => roots (Resolve.Names.collect g) _ _)

end ViveProofs.Effects.Visibility
