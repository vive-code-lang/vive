-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.Templates
import Vive.C.Destructors
import Vive.C.Scalar.Header.Tokens

/-! Read one ordinary member call or a descent and return site.
The element type and ordinal selected on descent must occur
in the return site’s offsetof expression. -/
namespace Vive.C.Resources.Threaded

open Scalar (Tokens)
open Scalar.Header (consume)

def jumpID (id : String) := do
  let n ← ((id.drop 1).dropRight 6).toNat?
  guard (id = label n "enter")
  return n

def resumeID (key : String) := do
  let n ← (key.drop 7).toNat?
  guard (key = returnTo n)
  return n

private def field : Tokens → Option (String × Path × Tokens)
  | .name name :: ts => do
    let ts ← consume "*)base)[index]" ts
    let (key,rest) := Path.read ts
    return (name,key,rest)
  | _ => none

private def ordinary : Tokens → Option (Act × Tokens)
  | .name name :: ts => do
    let (elem,i,ts) ← field (← consume "(&(((" ts)
    return (.drop elem i name,← consume "));" ts)
  | _ => none

private def enter (m : Mode) (ts : Tokens) : Option (Act × Tokens) := do
  let (elem,i,ts) ← field (← consume "up = frame; frame = &(((" ts)
  let .number code :: ts ← consume "); resume =" ts | none
  let .name target :: .symbol ";" :: .name addr :: .symbol ":" :: ts ← consume ";goto" ts | none
  let n ← jumpID target
  let pc ← resumeID addr
  let tail ← consume (m.restore elem i) ts
  return (.descend ⟨elem,i,n,code,pc⟩,tail)

def act (m : Mode) (ts : Tokens) := enter m ts <|> ordinary ts

private def arm (m : Mode) (ts : Tokens) : Option (Clause × Tokens) := do
  let (elem,path,ts) ← field (← consume "if (((" ts)
  let ts ← consume ".tag" ts
  let .symbol "==" :: .number tag :: .symbol ")" :: .symbol "{" :: ts := ts | none
  let (parts,ts) := Destructors.actions (act m) ts.length ts
  return (.tagged elem path tag parts,← consume "}" ts)

private def optional (m : Mode) (ts : Tokens) : Option (Clause × Tokens) := do
  let (elem,path,ts) ← field (← consume "if ((unsigned)(((" ts)
  let (tag,ts) ← polarity ts
  let ts ← consume ("== " ++ toString tag ++ ") {") ts
  let (parts,ts) := Destructors.actions (act m) ts.length ts
  return (.nullable elem path tag parts,← consume "}" ts)

def clause (m : Mode) (ts : Tokens) :=
  optional m ts <|> arm m ts <|> (act m ts).map (fun (a,rest) => (Clause.plain a,rest))

end Vive.C.Resources.Threaded
