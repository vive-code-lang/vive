-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.FrameField
import ViveProofs.CoreSyntax.Ebnf.Delimited
import ViveProofs.CoreSyntax.Frame.Groups.References

/-! A packed percent reference has the spelling and identifier
    classes of the maintained frame-ref production. -/
namespace ViveProofs.CoreSyntax.Ebnf.FrameRules
open Grammar.Rule (ref token)
open Header (Name)

abbrev RefWords := Header.GroupPath

theorem reference_words (r : FrameRules g) : Accepts g (ref "frame-ref") ws ↔
    ∃ (n : String) (tail : List String), Name n ∧ (∀ s ∈ tail, Name s) ∧ ws = "%" :: n :: tail.flatMap (fun s => [".",s]) := by
  have component (ws) : Accepts g (.seq (.literal ".") (token "NAME")) ws ↔ ∃ n, Name n ∧ ws = [".",n] := by
    rw [keyword]
    simp only [name_iff]
    constructor
    · rintro ⟨_,rfl,n,rfl,name_⟩; exact ⟨n,name_,rfl⟩
    · rintro ⟨n,name_,rfl⟩; exact ⟨_,rfl,n,rfl,name_⟩
  simp only [reference r.group,frameRef,keyword,name_first,series component]
  constructor
  · rintro ⟨_,rfl,n,_,rfl,ok,tail,valid,rfl⟩
    exact ⟨n,tail,ok,valid,rfl⟩
  · rintro ⟨n,tail,ok,valid,rfl⟩
    exact ⟨_,rfl,n,_,rfl,ok,tail,valid,rfl⟩

theorem reference_iff (r : FrameRules g) : Packed g (ref "frame-ref") w ↔ RefWords w := by
  rw [Packed.ref_iff r.group]
  change Packed g (.seq (.literal "%") (separated '.' (token "NAME") (token "NAME"))) w ↔ Header.GroupPath w
  have clean : Packed.Excludes g (token "NAME") '.' := fun _ h => Schemas.clear_name (Packed.identifier.mp h)
  rw [Packed.seq_iff]
  simp only [Packed.lit_iff,Packed.delimited_iff clean,Packed.identifier,Header.GroupPath]
  constructor
  · rintro ⟨_,n,rfl,rfl,parts,yes,shape⟩
    exact ⟨n,parts,rfl,yes,shape⟩
  · rintro ⟨n,parts,rfl,yes,shape⟩
    exact ⟨_,n,rfl,rfl,parts,yes,shape⟩

theorem resolved (r : FrameRules g) (s : Header.Frame words frame) (ref_ : Schemas.Groups.Mention frame w) :
    Packed g (ref "frame-ref") w := by
  have paths : Header.FramePaths frame := by cases s <;> assumption
  apply (reference_iff r).mpr
  rcases ref_ with item | ⟨exit_,mark⟩
  · exact paths.1 _ item
  · exact paths.2 _ exit_ (Schemas.marked_iff.mpr mark)

end ViveProofs.CoreSyntax.Ebnf.FrameRules

