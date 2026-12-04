-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Update

/-! Propose each assigned name as a loop rank in both directions.
    The check succeeds when every continuing path advances that name.
    Abrupt exits allow a loop with no recurrent path to settle. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
private def walk (k : Binding) (up : Bool) : (body : Block) → Option (Stride (towards k up).rank body.run)
  | .labels first steps => some (.labels first steps)
  | .done => some .done
  | .declare name _ _ body =>
    if clear : k ≠ .named name.text then (walk k up body).map (fun x => x.declare clear (stable body))
    else none
  | .assign name ty e body => do
    let update ← update? k up name.text e
    return (update.assign ty).after (← walk k up body)
  | .effect _ e body => do return (Stride.effect e).after (← walk k up body)
  | .inspect _ _ arms branches body => do
    if clear : Stride.Excludes k arms then
      let next := fun i => walk k up (branches i)
      if found : ∀ i, (next i).isSome then
        let stride := fun i => (next i).get (found i)
        let all := Stride.inspect clear stride (fun i => stable (branches i))
        return all.after (← walk k up body)
      else none
    else none
  | .branch _ e yes no body => do
    return (Stride.select e (← walk k up yes) (← walk k up no)).after (← walk k up body)
  | .loop .. | .count .. => none
  | .transfer s again => some (.transfer s again)
  | .ret s val => some (.retired s val)

private def assigned : Block → List Binding
  | .assign n _ _ b => .named n.text :: assigned b
  | .declare _ _ _ b | .effect _ _ b => assigned b
  | .inspect _ _ arms branches body => (List.finRange arms.size).flatMap (fun i => assigned (branches i)) ++ assigned body
  | .branch _ _ a b c => assigned a ++ assigned b ++ assigned c
  | _ => []

def affine? (test : Scalar) (body : Block) : Option (PLift (Descent (iteration test body.run))) :=
  let check := fun key up => do
    let s ← walk key up body
    if h : s.pace.normal ∧ s.pace.again then
      return PLift.up (s.descent (test := test) h)
    else none
  (assigned body ++ [Binding.cursor]).findSome? (fun n => check n true <|> check n false)

end Termination

end Vive.Compiler.Correspondence.Lexical
