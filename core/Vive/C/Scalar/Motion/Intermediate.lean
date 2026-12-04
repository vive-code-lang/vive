-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Target.Unit

/-! Propose a function with motion in its ordinary form and peeling
    in its hot form. The proposal uses the original parsed directives.
    Both actual endpoints must validate independently against it. -/
namespace Vive.C.Scalar.Motion

private def markers (lines : List String) : List String := Id.run do
  let mut tags := []
  for line in lines do
    let prefix_ := (line.trim.splitOn ":").head!
    let [stem,phase] := prefix_.splitOn "_motion_" | continue
    if phase == "init" then tags := (stem ++ "_entry") :: (stem ++ "_motion_") :: tags
    if let ["lap",n] := phase.splitOn "_" then
      if n.toNat?.isSome then tags := ("L" ++ n ++ ":") :: tags
  return tags

private def active (markers : List String) (branch : Preprocessor.Tree) :=
  !branch.lines.any (fun line => markers.any (fun tag => (line.splitOn tag).length != 1))

private def select (markers : List String) : Preprocessor.Tree → List String
  | .empty => []
  | .line line _ => [line]
  | .append a b => select markers a ++ select markers b
  | .when d arm => if d.takes (active markers arm) then select markers arm else []
  | .choice d a b =>
    if d.takes (active markers a && active markers b) then select markers a else select markers b
  | .alternative _ d e a b =>
    let on := active markers a && active markers b
    if d.takes on then select markers a else if e.takes on then select markers b else []

def intermediate? (source : String) : Option String := do
  guard (Preprocessor.switches source)
  guard ((source.splitOn "_short_").length > 1)
  let lines := (← Lexer.functionSource source).splitOn "\n"
  let tags := markers lines
  guard (!tags.isEmpty)
  let tree ← Preprocessor.read lines
  return String.intercalate "\n" (select tags tree.val)

end Vive.C.Scalar.Motion
