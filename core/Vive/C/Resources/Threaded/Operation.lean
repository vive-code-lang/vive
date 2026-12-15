-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.Templates
import Vive.C.Destructors
import Vive.C.Reader

/-! Read one ordinary member call or a descent and return site.
The element type and ordinal selected on descent must occur
in the return site’s offsetof expression. -/
namespace Vive.C.Resources.Threaded

open Read

def jumpID (id : String) := do
  let n ← ((id.drop 1).dropRight 6).toNat?
  guard (id = label n "enter")
  return n

def resumeID (key : String) := do
  let n ← (key.drop 7).toNat?
  guard (key = returnTo n)
  return n

private def field : Read (String × Path) := do
  let elem ← named
  skip "*)base)[index]"
  return (elem,← modifyGet Path.read)

def act (m : Mode) : Read Act := do
  if ← accept "up = frame; frame = &(((" then
    let (elem,path) ← field
    let code ← after "); resume =" number
    let some n := jumpID (← target ";") | failure
    let some pc := resumeID (← named) | failure
    skip ":"
    skip (m.restore elem path)
    return .descend ⟨elem,path,n,code,pc⟩
  let callee ← named
  let (elem,path) ← after "(&(((" field
  skip "));"
  return .drop elem path callee

private def arm (read : Read Clause) : Read Clause := do
  skip "if ("
  let nullable ← accept "(unsigned)("
  let (elem,path) ← after "((" field
  let tag ← if nullable then do
      let full ← polarity
      equal (after "==" number) full
      pure full
    else after ".tag ==" number
  let parts ← after ") {" (many read)
  skip "}"
  return (if nullable then Clause.nullable else Clause.tagged) elem path tag parts

def clause (m : Mode) : Read Clause := fun ts => read (.length ts) ts
where
  read : Fuel → Read Clause
    | .done => failure
    | .more next => arm (read (next ())) <|> Clause.plain <$> act m

end Vive.C.Resources.Threaded
