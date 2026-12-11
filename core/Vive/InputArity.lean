-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive

/-- List the parameters at the boundary the caller selected. -/
def inputArityError (entry : String) (names : List String) (given : Nat) : String :=
  let count := names.length
  let noun := if count == 1 then "input" else "inputs"
  s!"{entry}({String.intercalate ", " names}) expects {count} {noun}, got {given}"

end Vive
