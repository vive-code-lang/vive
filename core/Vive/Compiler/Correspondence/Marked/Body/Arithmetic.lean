-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.State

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

def operation : String → Option Arithmetic
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | _ => none

def number (c : Expression.Source) (site : Surface.Site) (kind : Arithmetic) (x y : Atom) : Action Datum := do
  let some info := c.fn.exprs[site.key]? | missing "requires a resolved numeric operator"
  let bounds ← readResult (domain c.types info.type)
  unless ← test (fits kind x y) do leave site .guard .trap
  let z := Atom.apply kind.op x y
  checked site bounds z
  return .atom z

end Vive.Compiler.Correspondence.Marked.Body
