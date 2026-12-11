-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Resolver.Sections
import ViveProofs.CoreSyntax.StorageOp.Resolver.Loans

/-! Every ordinary command belongs to an explicit catalog
    section, a delegated operation or an elaborated loan or
    synchronization command. -/
namespace ViveProofs.CoreSyntax.StorageOp.Resolver
open Vive.Core
open Check (OperandScope resolveOp resolveOrdinaryOp)

private theorem coverage : ∀ s ∈ sections, s.group ∈ [.integer,.lane,.float] ∨ s = slotOps ∨
    ∃ c ∈ catalog, s = c.rule := by
  simp [sections,moreOps,catalog,SectionId.rule,integerOps,laneOps,floatOps,slotOps]

private theorem registered (hit : Vive.Source.StorageOp.group? k = some g) :
    g ∈ [.integer,.lane,.float] ∨ Deferred k ∨ ActiveCommand k := by
  obtain ⟨s,hs,rfl,verb⟩ := Vive.Source.StorageOp.group_mem hit
  rcases coverage s hs with number | rfl | ⟨c,hc,rfl⟩
  · exact .inl number
  · have slots : ∀ f ∈ slotOps.families, ∀ name ∈ f.verbs, Container name := by decide
    obtain ⟨f,hf,hk⟩ := verb
    exact .inr (.inl (.inl (slots f hf k hk)))
  by_cases shared : Deferred k
  · exact .inr (.inl shared)
  obtain ⟨int,lane,fp,lib,bank⟩ := catalogName hit
  have direct : Direct k := by
    unfold Direct
    simp only [ne_eq,←int,←lane,←fp]
    cases c <;> exact ⟨by decide,by decide,by decide,lib,bank⟩
  exact .inr (.inr ⟨c,hc,verb,direct,shared⟩)

def Physical (rs : List Record) (s : OperandScope) (ws : List String) (op : Op) :=
  Inline rs s ws op ∨ Deferred.Meaning rs s ws op

theorem Physical.read (h : Physical p.records s ws op) : resolveOp p s ws = .ok op :=
  h.elim Inline.read Deferred.read

theorem Physical.lexical_on (names : NamesOn s ws) (env : NominalNames rs) (h : Physical rs s ws op) : Form ws := by
  rcases h with ⟨c,x⟩|x
  · exact c.lexical_on names env x
  · exact Deferred.lexical_on names env.fields x

theorem Physical.lexical (names : Names s) (env : NominalNames rs) (h : Physical rs s ws op) : Form ws :=
  Physical.lexical_on (names.on _) env h

def Ordinary (rs : List Record) (s : OperandScope) (ws : List String) (op : Op) :=
  Physical rs s ws op ∨ Generated.Meaning rs s ws op

theorem Ordinary.read (h : Ordinary p.records s ws op) : resolveOp p s ws = .ok op :=
  h.elim Physical.read Generated.read

theorem Ordinary.direct (h : Ordinary rs s ws op) : ∃ k args, ws = k::args ∧ Direct k := by
  rcases h with (⟨c,v⟩|v)|v
  · obtain ⟨_,_,rfl,t⟩ := c.tagged v
    exact ⟨_,_,rfl,t.2.1⟩
  · obtain ⟨_,_,rfl,t⟩ := Deferred.tagged v
    exact ⟨_,_,rfl,t.direct⟩
  · obtain ⟨_,_,rfl,t⟩ := Generated.tagged v
    exact ⟨_,_,rfl,t.facts.1⟩

theorem ordinary_iff : resolveOrdinaryOp p s ws = .ok op ↔ Ordinary p.records s ws op := by
  constructor
  · intro h
    rcases ws with _|⟨key,args⟩
    · cases h
    cases hit : Vive.Source.StorageOp.group? key with
    | none =>
      simp only [resolveOrdinaryOp,List.headD_cons,hit] at h
      exact .inr (Generated.resolve_iff.mp h)
    | some g =>
      rcases registered hit with number | shared | ⟨c,_,active⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at number
        rcases number with rfl | rfl | rfl <;>
          simp only [resolveOrdinaryOp,List.headD_cons,hit,malformed_iff] at h
      · rw [←shared.direct.ordinary] at h
        exact .inl (.inr ((Deferred.checked_iff shared).mp h))
      · rw [←active.ordinary] at h
        exact .inl (.inl ⟨c,(c.checked active).mp h⟩)
  · intro ok
    obtain ⟨k,_,rfl,t⟩ := ok.direct
    rw [←t.ordinary]
    exact ok.read

end ViveProofs.CoreSyntax.StorageOp.Resolver
