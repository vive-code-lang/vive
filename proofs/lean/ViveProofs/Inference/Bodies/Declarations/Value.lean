-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Arguments
import ViveProofs.Inference.Bodies.Declarations.Calls

/-! Erasing the restrictions from an ordinary expression gives
    exactly the discovery judgment for its lexical variables,
    operators, nested procedures and ordered arguments. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

theorem value (term : Term allowed e) (map : Resolves allowed hs w) :
    Accepts path w e ty ↔ Discovery.Value hs w.locals e ty := by
  induction term generalizing ty with
  | literal => exact ⟨fun _ => .number,fun _ => ⟨_,.literal⟩⟩
  | boolean => simp [Accepts,Bodies.boolean,Discovery.value_boolean]
  | name => simp [Accepts,name_iff,Rule.local,Discovery.value_name]
  | unary op arg ih =>
    rw [Discovery.value_unary,←ih,Accepts]
    exact typed_unary op
  | binary op left right ih i2 =>
    simp only [Discovery.value_binary,←ih,←i2]
    exact typed_binary op
  | predicate op left right ih i2 =>
    simp only [Discovery.value_binary,←ih,←i2]
    exact typed_predicate op
  | @call fn args call_ inputs ih =>
    have each (ts : List Ty) :
        (∃ ds, Args path w args.toList ts ds) ↔ args.size = ts.length ∧
          Discovery.Each (Discovery.Value hs w.locals) args.toList ts := by
      rw [arguments,Array.length_toList,each_change (fun x h t => ih x (Array.mem_toList.mp h) (ty := t))]
    constructor
    · rintro ⟨_,app⟩
      cases app with
      | procedure found typed =>
        obtain ⟨size,ok⟩ := (each _).mp ⟨_,typed⟩
        exact .call ((map fn call_ _ _).mpr found) size ok
    · intro val
      cases val with
      | call target size ok =>
        obtain ⟨_,typed⟩ := (each _).mpr ⟨size,ok⟩
        exact ⟨_,.procedure ((map fn call_ _ _).mp target) typed⟩

end ViveProofs.Inference.Bodies.Declarations
