-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.DiscoveryRules.Operators
import ViveProofs.Inference.Bodies.Conversions.DiscoveryRules.Arguments
import ViveProofs.Inference.Bodies.Declarations.Value

/-! Private discovery reads the equality part of a
    lexical expression. At a numeric conversion it
    learns the output and probes the input freely. -/
namespace ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
open Vive.Surface Vive.Surface.Elaboration Unification

theorem value (term : Term plan.allowed e) (map : Resolves plan hs w) :
    Accepted plan.target path w e ty ↔ Discovery.Value hs w.locals e ty := by
  induction term generalizing ty with
  | literal => exact ⟨fun _ => .number,fun _ => ⟨_,_,.literal⟩⟩
  | boolean => simp [Accepted,Conversions.boolean,Discovery.value_boolean]
  | name => simp [Accepted,Conversions.name,Rule.local,Discovery.value_name]
  | unary op _ ih =>
    rw [Discovery.value_unary,←ih,Accepted]
    exact typed_unary op
  | binary op _ _ ih i2 =>
    simp only [Discovery.value_binary,←ih,←i2]
    exact typed_binary op
  | predicate op _ _ ih i2 =>
    simp only [Discovery.value_binary,←ih,←i2]
    exact typed_predicate op
  | @call fn args call_ _ ih =>
    have each (ts : List Ty) :
        (∃ ks ds, Arguments plan.target path w args.toList ts ks ds) ↔ args.size = ts.length ∧
          Discovery.Each (Discovery.Value hs w.locals) args.toList ts := by
      rw [arguments,Array.length_toList,Declarations.each_change (fun x h t => ih x (Array.mem_toList.mp h) (ty := t))]
    rw [called]
    constructor
    · rintro ⟨ts,head,app⟩
      obtain ⟨size,ok⟩ := (each ts).mp app
      exact .call ((map fn call_ _ _).mpr head) size ok
    · intro val
      cases val with
      | call which size ok =>
        exact ⟨_,(map fn call_ _ _).mp which,(each _).mpr ⟨size,ok⟩⟩

end ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
