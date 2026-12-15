-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Preprocessor.Speed

/-! Read each definition as a balanced tree, retaining every line
    and both arms of a conditional for later target selection. -/
namespace Vive.C.Preprocessor.Projection

inductive Control where
  | expression (text : String)
  | defined (key : String) (positive : Bool)

@[inline] def scan (row : Substring) : Option Control := do
  let row := row.trimLeft
  guard (row.front == '#')
  let tail := (row.drop 1).trimLeft
  guard (tail.front == 'i')
  let op := (tail.takeWhile (fun c => c.isAlphanum || c == '_')).toString
  let body := (tail.drop op.length).trim.toString
  match op with
  | "if" => return .expression body
  | "ifdef" => return .defined body true
  | "ifndef" => return .defined body false
  | _ => none

def control (line : String) := scan line.toSubstring

def Control.evaluate (cfg : Settings) (defs : Defines) : Control → Option Bool
  | .expression s => test cfg defs s
  | .defined key positive => some ((defs.lookup key).isSome == positive)

def Control.pick (fast : Bool) : Control → Option Bool
  | .expression s => (Speed.inspect s).map (·.pick fast)
  | .defined .. => none

theorem Control.valid {c : Control} (picked : c.pick (Speed.enabled defs) = some take) : c.evaluate cfg defs = some take := by
  cases c
  · obtain ⟨t,_,rfl⟩ := Option.map_eq_some'.mp picked
    exact t.valid cfg defs
  · contradiction

structure Directive where
  text : String
  test_ : Control
  recognized : control text = some test_

private def opening (line : String) : Option {d : Directive // d.text = line} :=
  match read : control line with
  | some t => some ⟨⟨line,t,read⟩,rfl⟩
  | none => none

def special (text : String) :=
  let line := text.trimLeft
  line.startsWith "#" && !line.startsWith "#pragma "

def otherwise (d : Directive) := "#el" ++ d.text.drop 1

inductive Tree where
  | empty
  | line (text : String) (ordinary : special text = false)
  | append (a b : Tree)
  | when (d : Directive) (body : Tree)
  | choice (d : Directive) (yes no : Tree)
  | alternative (first second : Directive) (left right : Tree)

def Tree.lines : Tree → List String
  | .empty => []
  | .line s _ => [s]
  | .append a b => a.lines ++ b.lines
  | .when d x => d.text :: (x.lines ++ ["#endif"])
  | .choice d a b => d.text :: (a.lines ++ ["#else"] ++ b.lines ++ ["#endif"])
  | .alternative d e a b => d.text :: (a.lines ++ [otherwise e] ++ b.lines ++ ["#endif"])

private structure Cursor (input : List String) where
  tree : Tree
  rest : List String
  consumed : tree.lines ++ rest = input

private def empty (xs : List String) : Cursor xs := ⟨.empty,xs,rfl⟩

private def alternate (s : String) : Option {d : Directive // otherwise d = s} := do
  guard (s.startsWith "#elif ")
  let d ← opening ("#" ++ s.drop 3)
  if exact_ : otherwise d.val = s then return ⟨d.val,exact_⟩
  none

private def parse : Nat → (input : List String) → Option (Cursor input)
  | _,[] => some (empty [])
  | 0,_ => none
  | k+1,s :: xs => do
    if h : special s = false then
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
    | arm :: ys =>
      let d' ← alternate arm
      let no ← parse k ys
      match second : no.rest with
      | "#endif" :: tail =>
        let next ← parse k tail
        return ⟨.append (.alternative d.val d'.val yes.tree no.tree) next.tree,next.rest,by
          simp only [Tree.lines,d.property,d'.property,List.cons_append,List.append_assoc,List.nil_append,next.consumed,
            ← second,no.consumed,← first,yes.consumed]⟩
      | _ => none
    | [] => none

/-- The tree represents precisely the original sequence of lines. -/
def read (input : List String) : Option {t : Tree // t.lines = input} := do
  let c ← parse input.length input
  if done : c.rest = [] then return ⟨c.tree,by simpa [done] using c.consumed⟩ else none

end Vive.C.Preprocessor.Projection
