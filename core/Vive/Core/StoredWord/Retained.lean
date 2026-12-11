-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StoredWordBounds
import Vive.Core.Optimize.Elision.Provider

/-! A retained argument keeps its bound across a call when the provider
    and all reached workers honor the checked input plan. -/
namespace Vive.Core.StoredWord
open Reference

private def Advanced (inputs : InputPlan) (proc : CheckedProc) (pc : Nat) (s : Slots) (dst : Nat) (t : Slots) :=
  ∀ facts, Valid facts s → ∃ out, (dst,out) ∈ heldEdges inputs.writes proc pc facts ∧ Valid out t

private theorem advanced_call (site : proc.code[pc]? = some (.step (.call name types args ws) yes no))
    (ok : Bool) (same : ∀ i, i ∉ inputs.writes name args → t[i]? = s[i]?) :
    Advanced inputs proc pc s (if ok then yes else no) t := by
  intro facts valid
  refine ⟨forget facts (inputs.writes name args),?_,?_⟩
  · cases ok <;> simp [heldEdges,site]
  · exact valid.kept same

private theorem heldVisit (held : InputPlan.Held graph inputs grant)
    (trace : Provider.History graph policy grant proc start pc slots) :
    Analysis.Visit (Advanced inputs proc) start pc slots := by
  induction trace with
  | entry => exact .entry
  | jump _ site ih =>
    refine .next ih fun facts ok => ?_
    simpa [heldEdges,site] using edge_sound ok (.jump (policy := policy) site)
  | op _ site ran ih =>
    refine .next ih fun facts ok => ?_
    unfold heldEdges
    split
    · rename_i eq
      rw [site] at eq
      cases Option.some.inj eq
      contradiction
    · exact edge_sound ok (.op site ran)
  | denied _ site why ih =>
    refine .next ih fun facts ok => ?_
    have eligible := Provider.mayDeny why
    unfold heldEdges
    split
    · rename_i eq
      rw [site] at eq
      cases Option.some.inj eq
      cases eligible
    · exact edge_sound ok (.denied (policy := policy) site eligible)
  | scheduled _ site obs ih =>
    refine .next ih fun facts ok => ?_
    unfold heldEdges
    split
    · rename_i eq
      rw [site] at eq
      cases Option.some.inj eq
      cases obs
    · exact edge_sound ok (.scheduled (policy := policy) site obs)
  | windowRefused _ site _ ih => exact .next ih (advanced_call site false fun _ _ => rfl)
  | call _ site prep found child _ ih _ =>
    exact .next ih (advanced_call site _ fun _ kept => held.call prep found child kept)
  | native _ site prep found _ reply ih =>
    exact .next ih (advanced_call site _ fun _ kept => held.native prep found reply kept)

theorem retained_bound (held : InputPlan.Held graph inputs grant)
    (trace : Provider.History graph policy grant proc start pc slots)
    (row : (retainedBounds inputs.writes proc).bind (fun table => table[pc]?.join) = some facts)
    (read : readArg slots arg = .ok w) : w.toNat ≤ Frame.upper facts arg := by
  obtain ⟨table,solved,atPC⟩ := Option.bind_eq_some.mp row
  obtain ⟨c,_,rfl⟩ := Option.map_eq_some.mp solved
  obtain ⟨_,eq,valid⟩ := c.valid_visit (heldVisit held trace) (fun ok next => next _ ok)
  have := Option.some.inj (eq.symm.trans atPC)
  subst facts
  exact valid.arg read

end Vive.Core.StoredWord
