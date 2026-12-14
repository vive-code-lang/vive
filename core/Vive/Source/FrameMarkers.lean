-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import Vive.Identifier.Qualified
import Vive.Source.Delimited
import Vive.Source.Signature.Types

namespace Vive.Source

/-- Resolve a complete frame name first, then try its last component as a state. -/
@[inline] def frameLabel? (lookup : String → Option String) (n : String)
    (select : String → String → String := fun key state => key ++ "." ++ state) : Option String := do
  if let some key := lookup n then return key
  let (name,state) ← Identifier.qualified n
  return select (← lookup name) state

/-- Even an entry-file symbol must not be expressible as an
    unselected name in a different file. -/
def frameKey (symbol : String) :=
  if Identifier.valid symbol true then "#`frame_" ++ symbol else symbol

/-- A plain nominal cannot stand in for a borrowed frame. Leaving it
    plain would let the caller resolve it again in a different scope. -/
def issuedFrame? (lookup : String → Option String) (name : String) :=
  frameLabel? (fun n => (lookup n).filter fun key => frameKey key == key) name

def frameMarker (names : Std.HashMap String String) (word : String) :=
  if names.isEmpty || !hasMarker word '%' then word else
  (frameLabel? (names[·]?) (word.drop 1)).elim word ("%" ++ ·)

def Signature.hasGroups (s : Signature) :=
  s.entry.any (· matches .group _) || (s.ok.fields.any (hasMarker · '%') || s.err.fields.any (hasMarker · '%'))

/-- Physical declarations spell a lexical name even before their files are linked. -/
def framePath (token : String) :=
  hasMarker token '%' && (splitFields (token.drop 1) '.').all (Identifier.valid · true)

def Signature.badFrame? (f : Signature) : Option String :=
  let bad := fun w => hasMarker w '%' && !framePath w
  f.entry.findSome? (fun | .group w => if framePath w then none else some w | _ => none) <|>
    f.ok.fields.find? bad <|> f.err.fields.find? bad

def Signature.bindFrames (f : Signature) (names : Std.HashMap String String) : Signature :=
  if names.isEmpty || !f.hasGroups then f else
  let entry := f.entry.map fun
    | .group n => .group (frameMarker names n)
    | x => x
  let exit := fun (e : Exit) => {e with fields := e.fields.map (frameMarker names)}
  {f with entry,ok := exit f.ok,err := exit f.err}

end Vive.Source
