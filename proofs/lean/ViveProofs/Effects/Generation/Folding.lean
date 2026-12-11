-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Constants
import ViveProofs.Effects.Generation.Flow

namespace ViveProofs.Effects.Generation.Folding

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Inference.Package.Intervals.Folding (View view Condition Computes finish load constants_out)

/-- The type and selected target at each site, independent of its folded value. -/
def sites (xs : SiteMap ExprInfo) (key : Nat × Nat) := xs[key]?.map fun x => (x.type,x.call)

def Same (c d : Constants) := sites d.exprs = sites c.exprs

instance : Std.Refl Same := ⟨fun _ => rfl⟩
instance : Trans Same Same Same := ⟨fun a b => Eq.trans b a⟩

abbrev Stable (m : Constants.Fold α) := Relates Same m

/-- The interval reader preserves the complete solved view. Call coverage
    only needs the type and target projection of that view. -/
private theorem stable {op : Constants.Fold α} {spec : View → Condition α}
    (ok : ∀ g, Computes g op (spec g)) : Stable op := by
  constructor
  intro c x z run
  exact congrArg View.sites ((ok (view c)).success run).view

@[effect_steps] theorem finish_stable (e value check) : Stable (Constants.finish e value check) :=
  stable (fun g => finish g e value check)

@[effect_steps] theorem literal_stable (e n) : Stable (Constants.literal e n) :=
  stable (fun g => load g e n)

theorem unchanged (ok : constants c body = .ok d) : Same c d :=
  congrArg View.sites (constants_out ok).view

theorem targets (ok : constants c body = .ok d) (k : Nat × Nat) :
    d.exprs[k]?.map ExprInfo.call = c.exprs[k]?.map ExprInfo.call := by
  have hit := congrFun (unchanged ok) k
  simpa [sites,Function.comp_def] using congrArg (Option.map Prod.snd) hit

end ViveProofs.Effects.Generation.Folding
