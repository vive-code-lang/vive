-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Resolver

/-! Soundness and completeness of memoized package forwarding. Active
    keys correspond to ancestors of the current request. A well-founded
    derivation can never revisit one of them. -/
namespace ViveProofs.Effects.Package
open Vive.Surface.Package

private def Above (s : Scope) (root : Entry) (active : Std.HashSet String) :=
  ∀ k ∈ active, ∃ m n, Known s m ∧ key m n = k ∧ Below s root (m,n)

private theorem Above.fresh (before : Above s (m,n) active) (here : Known s m) (no : ¬ Below s (m,n) (m,n)) :
    ¬active.contains (key m n) := by
  intro present
  obtain ⟨owner,name,known,eq,path⟩ := before _ (Std.HashSet.mem_iff_contains.mpr present)
  obtain ⟨rfl,rfl⟩ := same known here eq
  exact no path

private theorem Above.descends (h : Above s (m,n) active) (known : Known s m) (edge : Depends s child (m,n)) :
    Above s child (active.insert (key m n)) := by
  intro k has
  rcases Std.HashSet.mem_insert.mp has with fresh|old
  · exact ⟨m,n,known,eq_of_beq fresh,.single edge⟩
  obtain ⟨a,b,owner,eq,path⟩ := h _ old
  exact ⟨a,b,owner,eq,(Relation.TransGen.single edge).trans path⟩

private theorem complete (h : Resolves s m n f) (coh : Coherent s) (known : Known s m)
    (memo : Memo s st) (active : Above s (m,n) st.active) : ∃ out, forwarded s m n st = .ok (f,out) := by
  induction h generalizing st with
  | member found => exact ⟨st,existing found⟩
  | @alias m n d r f out absent decl path follows project ih =>
    have rule := Resolves.alias absent decl path follows project
    cases hit : st.signatures[key m n]? with
    | some stored =>
      cases rule.unique coh (memo _ _ _ known hit)
      exact ⟨st,cached absent hit⟩
    | none =>
      have fresh := active.fresh known (rule.acyclic coh)
      have edge : Depends s (r.owner,r.callee) (m,n) := ⟨absent,d,r,decl,path,rfl⟩
      obtain ⟨after,call⟩ := ih (st := enter st (key m n)) path.known memo (active.descends known edge)
      refine ⟨save after (key m n) out,(descent absent hit).mpr ?_⟩
      exact ⟨d,r,f,after,decl,fresh,(destination_iff coh).mpr path,call,(projection_iff coh).mpr project,rfl⟩

theorem Idle.resolve (idle : Idle st) (memo : Memo s st) (coh : Coherent s) (known : Known s m)
    (path : Resolves s m n f) : ∃ out, forwarded s m n st = .ok (f,out) :=
  complete path coh known memo (fun k mem => (idle k (Std.HashSet.mem_iff_contains.mpr mem)).elim)

/-- The resolver accepts precisely the finite public import paths,
    independently of earlier successful requests cached in an idle state. -/
theorem resolve_iff (coh : Coherent s) (known : Known s m) (memo : Memo s st) (idle : Idle st) :
    (∃ out, forwarded s m n st = .ok (f,out)) ↔ Resolves s m n f :=
  ⟨fun ⟨_,ok⟩ => (checked coh known memo ok).resolved,idle.resolve memo coh known⟩

theorem cycle (coh : Coherent s) (known : Known s m) (memo : Memo s st) (bad : Below s (m,n) (m,n)) :
    ∃ reason, forwarded s m n st = .error reason := by
  cases run : forwarded s m n st with
  | error e => exact ⟨e,rfl⟩
  | ok out =>
    obtain ⟨f,after⟩ := out
    exact ((checked coh known memo run).resolved.acyclic coh bad).elim

end ViveProofs.Effects.Package
