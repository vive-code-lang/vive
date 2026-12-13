-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.Alternatives
import Vive.Source.HeaderKinds
import Vive.Source.Targets
import Vive.Surface.Frame.Codes

namespace Vive.Surface.Frame

def variantHead (slice : Substring) : Bool :=
  let slice := (Source.RowHead.after? slice "pub").getD slice
  let slice := (["opaque","sealed"].findSome? (Source.RowHead.after? slice)).getD slice
  let slice := (Source.RowHead.after? slice "mobile").getD slice
  Source.RowHead.begins slice ["variant"]

/-- Index the declared cases directly. Their order supplies every value. -/
def CodeGroup.variant? (family : String) (arms : List (List String)) : Option CodeGroup :=
  go arms {} #[]
where
  go : List (List String) → Std.HashMap String Nat → Array (String × Nat) → Option CodeGroup
    | [], byName, members =>
      if members.isEmpty then none else some {family, byName, members}
    | [] :: _, _, _ => none
    | (key :: _) :: rest, byName, members =>
      if Identifier.valid key true && !byName.contains key then
        go rest (byName.insert key members.size) (members.push (key,members.size))
      else none

/-- Case ordinals are a dense code family. All three header readers use the
    same arm order as Core's match. -/
def Codes.includeVariant (codes : Codes) (line : Source.Line) (qualified : String → String := id) : Codes := Id.run do
  let (_,_, "variant" :: raw :: fields) := Source.recordModifiers line.words | return codes
  let name := qualified (Source.Targets.name raw)
  if codes.direct.contains name then return codes
  let arms := Core.Syntax.Variants.declaredArms (Source.recordMembers fields).fields
  let some group := CodeGroup.variant? name arms | return codes
  return {codes with direct := codes.direct.insert name group}

end Vive.Surface.Frame
