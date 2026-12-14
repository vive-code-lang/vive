-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Original.Line
import ViveProofs.CoreSyntax.Linked.Visibility
import ViveProofs.CoreSyntax.Layouts.Binding

/-! Named frame expansion rewrites call arguments and leaves
    an ordinary physical instruction at its original site. -/
namespace ViveProofs.CoreSyntax.StorageOp.Original
open Vive.Source
open Vive.Frontend.Layouts

private theorem mode (plain : Literal (op::args)) : CallMode.parse? op = none := by
  simp [Literal,expansions] at plain
  unfold CallMode.parse?
  split <;> simp_all [Text.isPrefixOf_eq]

private theorem bound (plain : Literal (op::args)) : bindInputs fs ns op args = .ok args := by
  simp [Literal,expansions] at plain
  apply Layouts.idle
  simp_all [Layouts.Calling,←Layouts.directCall_iff,Vive.Source.Call.direct,Text.isPrefixOf_eq]

private theorem raw (plain : Literal ws) : supplied? fs ns label ws = .ok none ∧ bindWords fs ns ws = .ok ws := by
  cases ws with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks =>
    refine ⟨?_,?_⟩
    · cases ks with
      | nil => rfl
      | cons v vs => simp [supplied?,mode plain,pure,Except.pure]
    · simp [bindWords,bound plain,bind,Except.bind,pure,Except.pure]

theorem same (text : line.content = .text line.words) (plain : Literal (statement line.words).2) :
    bindingLines fs ns line = .ok line := by
  unfold bindingLines
  simp only [text,pure_bind]
  generalize eq : statement line.words = pair at plain ⊢
  rcases pair with ⟨name,args⟩
  obtain ⟨a,b⟩ := raw (fs := fs) (ns := ns) (label := name) plain
  simp only [a,b,bind,Except.bind,pure,Except.pure,Body.parts eq]
  split
  · change Except.ok {line with content := .text line.words} = _
    rw [←text]
  · rfl

theorem retained (source : Schemas.Groups.BodyMap ms path d out) (mem : ln ∈ d.body)
    (text : ln.content = .text ln.words) (plain : Literal (statement ln.words).2) : ln ∈ out := by
  rcases source with eq | ⟨fs,p,_,ns,_,_,_,ok⟩
  · rwa [←eq]
  have mapped := Array.toList_mapM (f := bindingLines (Schemas.Groups.inHeader path fs p ns) ns) (xs := d.body)
  rw [ok] at mapped
  apply Array.mem_toList.mp
  exact ((Linked.mapped _ _ mapped.symm).2 ln).mpr ⟨ln,Array.mem_toList.mpr mem,same text plain⟩

end ViveProofs.CoreSyntax.StorageOp.Original
