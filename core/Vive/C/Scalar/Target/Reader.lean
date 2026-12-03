-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Target.Tree

/-! Every successful read accounts for all the input lines, including
    both arms of a conditional. The reader retains their exact text. -/
namespace Vive.C.Scalar.Preprocessor

private structure Cursor (input : List String) where
  tree : Tree
  rest : List String
  consumed : tree.lines ++ rest = input

private def empty (xs : List String) : Cursor xs := ⟨.empty,xs,rfl⟩

private def parse : Nat → (input : List String) → Option (Cursor input)
  | _,[] => some (empty [])
  | 0,_ => none
  | k+1,s :: xs => do
    if h : s.startsWith "#" = false then
      let next ← parse k xs
      return ⟨.append (.line s h) next.tree,next.rest,by simp [Tree.lines,next.consumed]⟩
    let some d := opening s | return empty (s :: xs)
    let yes ← parse k xs
    match first : yes.rest with
    | "#endif" :: ys =>
      let next ← parse k ys
      return ⟨.append (.when d.val yes.tree) next.tree,next.rest,by
        simp only [Tree.lines,d.property,List.cons_append,List.append_assoc,List.nil_append,next.consumed,
          ← first,yes.consumed]⟩
    | "#else" :: ys =>
      let no ← parse k ys
      match second : no.rest with
      | "#endif" :: tail =>
        let next ← parse k tail
        return ⟨.append (.choice d.val yes.tree no.tree) next.tree,next.rest,by
          simp only [Tree.lines,d.property,List.cons_append,List.append_assoc,List.nil_append,next.consumed,
            ← second,no.consumed,← first,yes.consumed]⟩
      | _ => none
    | _ => none

/-- The tree represents precisely the original sequence of lines. -/
def read (input : List String) : Option {t : Tree // t.lines = input} := do
  let c ← parse input.length input
  if done : c.rest = [] then return ⟨c.tree,by simpa [done] using c.consumed⟩ else none

end Vive.C.Scalar.Preprocessor
