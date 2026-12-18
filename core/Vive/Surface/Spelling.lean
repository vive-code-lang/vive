-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.TypeAnnotation
import Vive.Source.Targets
import Vive.Surface.Token

namespace Vive.Surface

/-- Match semantic labels first. Quote the parts only when emitting source. -/
def spellPlace (name : String) : String :=
  if validName name then name else ".".intercalate ((name.splitOn ".").map spellName)

private def quotedParts (name : String) :=
  ".".intercalate <| (name.splitOn ".").map fun part =>
    if part.contains '-' && Identifier.valid part true then spellName part else part

/-- A type argument can name a hyphenated declaration. Keep array dimensions
    and interval bounds in their numeric spelling. -/
def spellType (ty : String) : String :=
  if !ty.contains '-' || ty.contains ':' || ty.contains '#' then ty else
    let item := Frame.unanchored ty
    render item.length item ++ Frame.mapAnchors (ty.drop item.length) quotedParts
where
  render : Nat → String → String
    | 0, t => t
    | fuel+1, t => Id.run do
      if t.front == '&' then return "&" ++ render fuel (t.drop 1)
      if t.back == ']' then
        let item := (t.toSubstring.dropRightWhile (· != '[')).dropRight 1
        return render fuel item.toString ++ t.extract item.stopPos t.endPos
      let head := Text.before t '<'
      let name := quotedParts head
      if head == t then return name
      if head == "range" then return t
      let .ok args := Core.TypeExpr.applicationArgs t head | return t
      let args := match head, args with
        | "array", [item,n] => [render fuel item,n]
        | _, _ => args.map (render fuel)
      return name ++ "<" ++ ",".intercalate args ++ ">"

/-- A concrete specialization already carries its type arguments. -/
def spellTarget (target : String) : String :=
  if !target.contains '<' then spellPlace target else
    let base := Source.Targets.name target
    spellPlace base ++ spellType (target.drop base.length)

end Vive.Surface
