-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Regions.Activation

/-! A contract may constrain some procedure frames and leave the rest
    free to implement an adapter. Close it under invocation so that
    these intervening frames can always be expanded into local steps
    and summarized back into a call. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference Region.Reference

namespace Nested
variable {σ : Type} {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {calls more property : Contract σ}

private theorem steps (h : entails calls more) (s : Local p policy oracle calls x tr y) :
    Local p policy oracle more x tr y := by
  cases s with
  | direct a d => exact .direct a d
  | call a r => exact .call a (h r)

theorem lifts (h : entails calls more) : entails (Activated p policy oracle calls) (Activated p policy oracle more) := by
  rintro f m host stop out last ⟨n,path⟩
  have go : ∀ {x tr y k}, Region.Walk (Local p policy oracle calls) k x tr y →
      Region.Walk (Local p policy oracle more) k x tr y := fun w => by
    induction w with
    | nil => exact .nil
    | cons first _ ih => exact .cons (steps h first) ih
  exact ⟨n,go path⟩

def closed (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (property : Contract σ) : Contract σ :=
  fun f m a stop out z => ∃ r : Contract σ, r f m a stop out z ∧
    entails r (actual p policy oracle) ∧ entails r property ∧ entails r (Activated p policy oracle r)

theorem runs : entails (closed p policy oracle property) (actual p policy oracle) := by
  rintro _ _ _ _ _ _ ⟨_,h,ok,_⟩; exact ok h

theorem holds : entails (closed p policy oracle property) property := by
  rintro _ _ _ _ _ _ ⟨_,h,_,ok,_⟩; exact ok h

theorem mono (imp : entails property more) : entails (closed p policy oracle property) (closed p policy oracle more) := by
  rintro _ _ _ _ _ _ ⟨r,h,ran,ok,next⟩
  exact ⟨r,h,ran,fun x => imp (ok x),next⟩

theorem decompose : entails (closed p policy oracle property) (Activated p policy oracle (closed p policy oracle property)) := by
  rintro _ _ _ _ _ _ ⟨r,h,ran,ok,body⟩
  exact lifts (fun r' => ⟨r,r',ran,ok,body⟩) (body h)

theorem compose (h : property f m a stop out z)
    (body : Activated p policy oracle (closed p policy oracle property) f m a stop out z) :
    closed p policy oracle property f m a stop out z := by
  let r : Contract σ := fun f m a stop out z => property f m a stop out z ∧
    Activated p policy oracle (closed p policy oracle property) f m a stop out z
  have sub : entails (closed p policy oracle property) r := fun v => ⟨holds v,decompose v⟩
  refine ⟨r,⟨h,body⟩,?_,fun v => v.1,?_⟩
  · exact fun v => Activated.actual runs v.2
  · exact fun v => lifts sub v.2

theorem induction (step : entails (Activated p policy oracle (closed p policy oracle property)) property) :
    entails (actual p policy oracle) property := by
  have ok : entails (Activated p policy oracle (closed p policy oracle property)) (closed p policy oracle property) :=
    fun h => compose (step h) h
  intro f m a r s z h
  exact holds (induction_on_calls ok h)

end Nested

end Vive.Compiler.Correspondence.Lexical
