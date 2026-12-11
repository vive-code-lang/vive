-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Arithmetic
import Vive.Compiler.Correspondence.Marked.Body.State
import Vive.Compiler.Correspondence.Marked.Division

/-! A checked intermediate may initiate cleanup before the surrounding
call transfers any argument. Its overflow condition agrees with the
mathematical bounds on the word operation. -/

namespace Vive.Compiler.Correspondence.Marked.Body

def fits (kind : Arithmetic) (x y : Atom) : Test :=
  match kind with
  | .add => ⟨.le, x, .apply .add x y⟩
  | .sub => ⟨.le, y, x⟩
  | .mul => ⟨.eq, .apply .mulHi x y, .literal 0⟩

theorem fits_exact (kind : Arithmetic) (x : Atom.value env left = some (.word a))
    (y : Atom.value env right = some (.word b)) :
    (fits kind left right).value env = some (Arithmetic.fits kind a b) := by
  rw [← Arithmetic.guard_exact]
  cases kind <;> simp [fits, Test.value, Atom.word?, Atom.apply_value, Atom.value, x, y, Arithmetic.passes]

def signedAdd (x y : Atom) : Test :=
  let z := Atom.apply .add x y
  ⟨.lt, .apply .band (.apply .xor x z) (.apply .xor y z), .literal SignedWord.sign⟩

def signedSub (x y : Atom) : Test :=
  let z := Atom.apply .sub x y
  ⟨.lt, .apply .band (.apply .xor x y) (.apply .xor x z), .literal SignedWord.sign⟩

theorem signedAdd_exact (x : Atom.value env left = some (.word a)) (y : Atom.value env right = some (.word b)) :
    (signedAdd left right).value env = some (decide (SignedWord.fits (SignedWord.integer a + SignedWord.integer b))) := by
  simp [signedAdd, Test.value, Atom.word?, Atom.apply_value, Atom.value, x, y, Core.IR.Bin.eval, Core.IR.Cmp.eval,
    SignedWord.add_fits]

theorem signedSub_exact (x : Atom.value env left = some (.word a)) (y : Atom.value env right = some (.word b)) :
    (signedSub left right).value env = some (decide (SignedWord.fits (SignedWord.integer a - SignedWord.integer b))) := by
  simp [signedSub, Test.value, Atom.word?, Atom.apply_value, Atom.value, x, y, Core.IR.Bin.eval, Core.IR.Cmp.eval,
    SignedWord.sub_fits]

def operation : String → Option Arithmetic
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | _ => none

def number (c : Expression.Source) (site : Surface.Site) (kind : Arithmetic) (x y : Atom) : Action Datum := do
  let some info := c.fn.exprs[site.key]? | missing "requires a resolved numeric operator"
  let bounds ← readResult (domain c.types info.type)
  let valid ← if bounds.signed then
      match kind with
      | .add => test (signedAdd x y)
      | .sub => test (signedSub x y)
      | .mul => missing "signed multiplication"
    else test (fits kind x y)
  unless valid do leave site .guard .trap
  let z := Atom.apply kind.op x y
  checked site bounds z
  return .atom z

def divided (site : Surface.Site) (rem : Bool) (x y : Atom) : Action Atom := do
  unless ← test (Test.nonzero y) do leave site .guard .trap
  return .division rem x y

def shifted (site : Surface.Site) (left : Bool) (x count : Atom) : Action Atom := do
  unless ← test ⟨.le,count,.literal 63⟩ do leave site .guard .trap
  if left then
    let room := Atom.apply .shr (.literal 0xffff_ffff_ffff_ffff) count
    unless ← test ⟨.le,x,room⟩ do leave site .guard .trap
    return .apply .shl x count
  else return .apply .shr x count

end Vive.Compiler.Correspondence.Marked.Body
