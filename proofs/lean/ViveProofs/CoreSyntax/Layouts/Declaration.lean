-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Lists
import ViveProofs.CoreSyntax.Layouts.Binding
import ViveProofs.CoreSyntax.Layouts.Order

/-! A layout pass can change formal types and grouped operands.
    It retains lexical declaration metadata and the identity of
    the authored procedure. Each body row keeps its position. -/
namespace ViveProofs.CoreSyntax.Layouts
open Vive.Source (Declaration Procedure Module)
open Vive.Frontend.Layouts (grouped groups expandDeclaration annotate expandModule annotated infer)
open Vive.Core (Result)

def meta (d : Declaration) : Declaration := {d with body := #[], procedure := none}

def mark (p : Procedure) := (p.name,p.cold,p.frame.logical)

structure SameDecl (a b : Declaration) : Prop where
  info : meta b = meta a
  identity : b.procedure.map mark = a.procedure.map mark
  lines : Matches Authored a.body.toList b.body.toList
  unindexed : a.procedure = none → b = a

theorem SameDecl.refl (d : Declaration) : SameDecl d d := ⟨rfl,rfl,.refl Authored.refl _,fun _ => rfl⟩

theorem SameDecl.trans (h : SameDecl a b) (g : SameDecl b c) : SameDecl a c :=
  ⟨g.info.trans h.info,g.identity.trans h.identity,h.lines.trans g.lines (fun _ _ _ => Authored.trans),
    fun no => let same := h.unindexed no; (g.unindexed (same.symm ▸ no)).trans same⟩

theorem SameDecl.header (h : SameDecl a b) : b.header = a.header := by
  have eq := congrArg Declaration.header h.info
  exact eq

theorem SameDecl.names (h : SameDecl a b) : b.sourceName? = a.sourceName? ∧ b.sourceSlots = a.sourceSlots := by
  have name := congrArg Declaration.sourceName? h.info
  have slots := congrArg Declaration.sourceSlots h.info
  exact ⟨name,slots⟩

theorem SameDecl.proc (h : SameDecl a b) (parsed : b.procedure = some p) :
    ∃ q, a.procedure = some q ∧ p.name = q.name ∧ p.cold = q.cold ∧ p.frame.logical = q.frame.logical := by
  have eq := h.identity
  rw [parsed] at eq
  cases entry : a.procedure <;> simp [entry,mark] at eq
  exact ⟨_,rfl,eq⟩

theorem groups_mark (input : groups frames path p = .ok (q,names)) : mark q = mark p := by
  by_cases group : grouped p.frame <;> simp only [groups,group,↓reduceIte,pure_bind] at input
  · repeat' obtain ⟨_,_,input⟩ := Result.bind_ok input
    cases input
    rfl
  · cases input; rfl

theorem declaration (h : expandDeclaration frames path a = .ok b) : SameDecl a b := by
  unfold expandDeclaration at h
  cases first : a.procedure <;> simp only [first] at h
  case none => cases h; exact .refl a
  case some src =>
    obtain ⟨⟨p,names⟩,parsed,h⟩ := Result.bind_ok h
    have tag := groups_mark (Result.of_mapError parsed)
    obtain ⟨rows,map,h⟩ := Result.bind_ok h
    cases h
    have eq : mark p = mark src := by
      rw [tag]
      unfold Vive.Source.Signature.bindFrames
      split <;> rfl
    refine ⟨rfl,?_,Matches.array (fun _ _ => binding) map,by simp [first]⟩
    split <;> simp [first,mark] at eq ⊢ <;> exact eq

theorem annotated_decl (facts) (path) (d : Declaration) : SameDecl d (annotate facts path d) := by
  unfold annotate
  cases e : d.procedure
  · exact .refl _
  · exact ⟨rfl, by simp [e,mark], .refl Authored.refl _,by simp [e]⟩

structure SameUnit (a b : Module) : Prop where
  file : b.file = a.file
  imports : b.dependencies = a.dependencies
  decls : Matches SameDecl a.declarations.toList b.declarations.toList

theorem SameUnit.refl (m : Module) : SameUnit m m := ⟨rfl,rfl,.refl SameDecl.refl _⟩

theorem SameUnit.trans (h : SameUnit a b) (g : SameUnit b c) : SameUnit a c :=
  ⟨g.file.trans h.file,g.imports.trans h.imports,h.decls.trans g.decls (fun _ _ _ => SameDecl.trans)⟩

theorem expanded (h : expandModule schemas a = .ok b) : SameUnit a b := by
  unfold expandModule at h
  obtain ⟨ds,map,h⟩ := Result.bind_ok h
  cases h
  exact ⟨rfl,rfl,Matches.array (fun _ _ => declaration) map⟩

theorem typed (facts) (m : Module) : SameUnit m (annotated facts m) := by
  refine ⟨rfl,rfl,?_⟩
  simp only [annotated,Array.toList_map]
  exact Matches.map (annotated_decl facts _) _

abbrev Retains := Matches SameUnit

theorem inference (modules : List Module) : Retains modules (infer modules) := by
  unfold infer Vive.Frontend.Layouts.annotations
  split
  · exact Matches.map (typed _) _
  · exact .refl SameUnit.refl _

theorem resolve (h : Vive.Frontend.Layouts.resolve ms = .ok ns) : Retains ms ns := by
  unfold Vive.Frontend.Layouts.resolve Vive.Frontend.Layouts.withLayouts at h
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  split at h
  · cases h; exact inference ms
  · obtain ⟨_,map,h⟩ := Result.bind_ok h
    cases h
    exact (Matches.mapM (fun _ _ => expanded) map).trans (inference _) (fun _ _ _ => SameUnit.trans)

end ViveProofs.CoreSyntax.Layouts
