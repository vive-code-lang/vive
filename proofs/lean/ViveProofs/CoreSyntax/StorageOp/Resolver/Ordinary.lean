-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Resolver.Sections
import ViveProofs.CoreSyntax.StorageOp.Resolver.Loans

/-! Every ordinary command belongs to an explicit catalog
    section, a delegated operation or an elaborated loan or
    synchronization command. -/
namespace ViveProofs.CoreSyntax.StorageOp.Resolver
open Vive.Core
open Check (OperandScope resolveOp resolveOrdinaryOp resolveKeyOrWordOp)

private def Claims (k : String) := Generated.Tag k ∨ ActiveCommand k

private instance : Decidable (Claims k) := by unfold Claims; infer_instance

private theorem avoids (h : ¬Claims k) (yes : Claims n) : k ≠ n := fun e => h (e.symm ▸ yes)

private theorem tail (h : ¬Claims k) :
    resolveOrdinaryOp p s (k::args) = resolveKeyOrWordOp p s (k::args) := by
  unfold resolveOrdinaryOp
  split
  all_goals try rfl
  all_goals conv => lhs; expose_reader
  all_goals dsimp only
  all_goals repeat' rw [dif_neg (avoids h (by decide))]

def Physical (rs : List Record) (s : OperandScope) (ws : List String) (op : Op) :=
  Inline rs s ws op ∨ Key.Meaning rs s ws op

theorem Physical.read (h : Physical p.records s ws op) : resolveOp p s ws = .ok op :=
  h.elim Inline.read Key.read

theorem Physical.lexical_on (names : NamesOn s ws) (env : NominalNames rs) (h : Physical rs s ws op) : Form ws := by
  rcases h with ⟨c,x⟩|x
  · exact c.lexical_on names env x
  · exact Key.lexical_on names env.fields x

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
  · obtain ⟨_,_,rfl,t⟩ := Key.tagged v
    exact ⟨_,_,rfl,t.direct⟩
  · obtain ⟨_,_,rfl,t⟩ := Generated.tagged v
    exact ⟨_,_,rfl,t.facts.1⟩

theorem ordinary_iff : resolveOrdinaryOp p s ws = .ok op ↔ Ordinary p.records s ws op := by
  constructor
  · intro h
    rcases ws with _|⟨key,args⟩
    · change resolveKeyOrWordOp p s [] = .ok op at h
      exact .inl (.inr (Key.resolve_iff.mp h))
    by_cases builtin : Claims key
    · rcases builtin with g|⟨c,_,v⟩
      · rw [←g.facts.1.ordinary] at h
        exact .inr ((Generated.checked_iff g).mp h)
      · rw [←v.ordinary] at h
        exact .inl (.inl ⟨c,(c.checked v).mp h⟩)
    · rw [tail builtin] at h
      exact .inl (.inr (Key.resolve_iff.mp h))
  · intro ok
    obtain ⟨k,_,rfl,t⟩ := ok.direct
    rw [←t.ordinary]
    exact ok.read

end ViveProofs.CoreSyntax.StorageOp.Resolver
