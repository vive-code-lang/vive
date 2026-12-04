-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Interpolation
import ViveProofs.CoreSyntax.Physical.Maps.Resolve

/-! One layout assignment determines a valid worker name and the
    source and optional separate destination layouts. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (ByteLayout)
open Vive.Core.LayoutFamily (Choice specialize)
open Header (Name identifier_iff bind_iff)

abbrev Instance := String × ByteLayout × Option ByteLayout

def Planes (c : Choice) (i o : String) (src : ByteLayout) (dst : Option ByteLayout) :=
  (i = "inplace" ∧ Uses c o src ∧ dst = none) ∨
  (i ≠ "inplace" ∧ ∃ out, Uses c i src ∧ Uses c o out ∧ dst = some out)

def Variant (n i o : String) (c : Choice) (r : Instance) :=
  Renders c n r.1 ∧ Name r.1 ∧ Planes c i o r.2.1 r.2.2

theorem specialize_iff : specialize n i o c = .ok r ↔ Variant n i o c r := by
  rcases r with ⟨k,src,dst⟩
  by_cases place : i = "inplace"
  all_goals
    simp [specialize,place,bind_iff,identifier_iff,resolve_iff,Variant,←render_iff,Planes,pure,Except.pure]
  · constructor
    · rintro ⟨v,ok,name,⟨valid,rfl⟩,rfl,rfl,rfl⟩
      exact ⟨rfl,valid,ok,rfl⟩
    · rintro ⟨rfl,valid,ok,rfl⟩
      exact ⟨src,ok,_,⟨valid,rfl⟩,rfl,rfl,rfl⟩
  · constructor
    · rintro ⟨a,output,b,input,name,⟨valid,rfl⟩,rfl,rfl,rfl⟩
      exact ⟨rfl,valid,input,a,output,rfl⟩
    · rintro ⟨rfl,valid,input,a,output,rfl⟩
      exact ⟨a,output,src,input,_,⟨valid,rfl⟩,rfl,rfl,rfl⟩

end ViveProofs.CoreSyntax.Physical.Maps
