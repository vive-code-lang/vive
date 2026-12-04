-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Target.Tree

/-! Every successful read accounts for all the input lines, including
    both arms of a conditional. The reader retains their exact text. -/
namespace Vive.C.Scalar.Preprocessor

private structure Cursor (g : Grammar) (input : List String) where
  tree : Tree g
  rest : List String
  consumed : tree.lines ++ rest = input

private def empty (xs : List String) : Cursor g xs := ⟨.empty,xs,rfl⟩

private def alternate (g : Grammar) (s : String) : Option {d : g.Key // otherwise g d = s} := do
  guard (s.startsWith "#elif ")
  let d ← g.opening ("#" ++ s.drop 3)
  if exact_ : otherwise g d.val = s then return ⟨d.val,exact_⟩
  none

private def parse (g : Grammar) : Nat → (input : List String) → Option (Cursor g input)
  | _,[] => some (empty [])
  | 0,_ => none
  | k+1,s :: xs => do
    if h : g.special s = false then
      let next ← parse g k xs
      return ⟨.append (.line s h) next.tree,next.rest,by simp [Tree.lines,next.consumed]⟩
    let some d := g.opening s | return empty (s :: xs)
    let yes ← parse g k xs
    match first : yes.rest with
    | "#endif" :: ys =>
      let next ← parse g k ys
      return ⟨.append (.when d.val yes.tree) next.tree,next.rest,by
        simp only [Tree.lines,d.property,List.cons_append,List.append_assoc,List.nil_append,next.consumed,
          ← first,yes.consumed]⟩
    | "#else" :: ys =>
      let no ← parse g k ys
      match second : no.rest with
      | "#endif" :: tail =>
        let next ← parse g k tail
        return ⟨.append (.choice d.val yes.tree no.tree) next.tree,next.rest,by
          simp only [Tree.lines,d.property,List.cons_append,List.append_assoc,List.nil_append,next.consumed,
            ← second,no.consumed,← first,yes.consumed]⟩
      | _ => none
    | arm :: ys =>
      if enabled : g.chains then
        let d' ← alternate g arm
        let no ← parse g k ys
        match second : no.rest with
        | "#endif" :: tail =>
          let next ← parse g k tail
          return ⟨.append (.alternative enabled d.val d'.val yes.tree no.tree) next.tree,next.rest,by
            simp only [Tree.lines,d.property,d'.property,List.cons_append,List.append_assoc,List.nil_append,next.consumed,
              ← second,no.consumed,← first,yes.consumed]⟩
        | _ => none
      else none
    | [] => none

/-- The tree represents precisely the original sequence of lines. -/
def readWith (g : Grammar) (input : List String) : Option {t : Tree g // t.lines = input} := do
  let c ← parse g input.length input
  if done : c.rest = [] then return ⟨c.tree,by simpa [done] using c.consumed⟩ else none

def read := readWith simple

end Vive.C.Scalar.Preprocessor
