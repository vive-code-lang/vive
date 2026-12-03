-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Constants
import ViveProofs.Effects.Generation.Flow

namespace ViveProofs.Effects.Generation.Folding

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open scoped ViveProofs.Effects.Generation

/-- The type and selected target at each site, independent of its folded value. -/
def sites (xs : SiteMap ExprInfo) (key : Nat × Nat) := xs[key]?.map fun x => (x.type,x.call)

def Same (c d : Constants) := sites d.exprs = sites c.exprs

instance : Std.Refl Same := ⟨fun _ => rfl⟩
instance : Trans Same Same Same := ⟨fun a b => Eq.trans b a⟩

abbrev Stable (m : Constants.Fold α) := Relates Same m

private theorem update (hit : xs[k]? = some old) :
    sites (xs.insert k {old with constant := value}) = sites xs := by
  funext j
  by_cases eq : k = j
  · subst j; simp [sites,hit]
  · simp [sites,Std.HashMap.getElem?_insert,eq]

@[effect_steps] theorem finish_stable (e value check) : Stable (Constants.finish e value check) := by
  constructor
  intro q x z run
  unfold Constants.finish at run
  obtain ⟨_,_,init,h⟩ := (reads_bind ..).mp run
  cases init
  cases old : q.exprs[e.site.key]? <;> simp only [old] at h
  · cases h
    rfl
  · cases value
    · cases h
      rfl
    · repeat' first
        | (cases h <;> exact update old)
        | split at h

attribute [local effect_steps] Relates.lift Relates.pure Relates.get

local macro "keeps_sites" : tactic => `(tactic|
  repeat' first
    | rfl
    | flow_step Relates.bind)

@[effect_steps] theorem literal_stable (e n) : Stable (Constants.literal e n) := by
  unfold Constants.literal
  keeps_sites

private theorem readers :
    (∀ e, Stable (Constants.foldExpr e)) ∧ (∀ b, Stable (Constants.foldBlock b)) := by
  apply Constants.foldExpr.mutual_induct
    (fun e => Stable (Constants.foldExpr e))
    (fun b => Stable (Constants.foldBlock b))
  all_goals intros
  all_goals first
    | unfold Constants.foldExpr
    | unfold Constants.foldBlock
  all_goals keeps_sites
  all_goals simp only [Stable] at *
  all_goals solve_by_elim only [*]

theorem unchanged (ok : constants c body = .ok d) : Same c d := by
  unfold constants at ok
  cases result : Pass.finish (Constants.foldBlock body) c with
  | error e => rw [result] at ok; cases ok
  | ok pair =>
    obtain ⟨x,z⟩ := pair
    simp [result] at ok
    cases ok
    exact (readers.2 body).success (ViveProofs.Parser.finish_iff.mp result)

theorem targets (ok : constants c body = .ok d) (k : Nat × Nat) :
    d.exprs[k]?.map ExprInfo.call = c.exprs[k]?.map ExprInfo.call := by
  have hit := congrFun (unchanged ok) k
  simpa [sites,Function.comp_def] using congrArg (Option.map Prod.snd) hit

end ViveProofs.Effects.Generation.Folding
