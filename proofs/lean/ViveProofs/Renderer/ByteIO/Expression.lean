-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteIO.Model
import ViveProofs.Text.Fields
import ViveProofs.Text.Join

/-! Read the lane offsets and shifts of a portable load from C source. -/
namespace ViveProofs.Renderer.ByteIO
open Vive.Core

open Text.Fields (strip strip_append number number_prefix)

private theorem chars (x y : String) : (x++y).toList = x.toList ++ y.toList := rfl

private def start (addr : String) := "(uint64_t)(" ++ addr ++ ")["
private def shifted (cs : List Char) := cs.take 2 == ['(','(']

private def withShift (addr : String) (index shift : Nat) :=
  let ref := start addr ++ toString index ++ "]"
  if shift == 0 then ref else "(" ++ ref ++ " << " ++ toString shift ++ ")"

/-- Read one octet after an explicit uint64_t cast and an optional
    parenthesized shift. The address is a supplied subexpression. -/
def readLane (addr : String) (src : List Char) : Option (Lane × List Char) := do
  let move := shifted src
  let lead := if move then ("(" ++ start addr).toList else (start addr).toList
  let rest ← strip lead src
  let (i,rest) ← number ']' rest
  if move then
    let rest ← strip " << ".toList rest
    let (bits,rest) ← number ')' rest
    return (⟨i,bits⟩,rest)
  return (⟨i,0⟩,rest)

private theorem read_start (addr : String) (more : List Char) :
    shifted ((start addr).toList ++ more) = false ∧ shifted ('(' :: (start addr).toList ++ more) = true :=
  ⟨rfl,rfl⟩

private theorem first (addr : String) (index shift : Nat) (tail : List Char) :
    readLane addr ((withShift addr index shift).toList ++ tail) = some (⟨index,shift⟩,tail) := by
  have offset := number_prefix (stop := ']') (by decide) index
  have bits := number_prefix (stop := ')') (by decide) shift
  unfold withShift
  by_cases h : shift = 0
  · subst shift
    simp only [beq_self_eq_true,ite_true,chars,List.append_assoc]
    change readLane addr ((start addr).toList ++ ((toString index).toList ++ ']' :: tail)) = _
    simp only [readLane,(read_start addr _).1,Bool.false_eq_true,ite_false,strip_append,
      Option.bind_eq_bind,Option.some_bind,offset]
    rfl
  · simp only [beq_iff_eq,h,ite_false,chars,List.append_assoc]
    let rest := (toString index).toList ++ ']' :: (" << ".toList ++ ((toString shift).toList ++ ')' :: tail))
    change readLane addr ('(' :: ((start addr).toList ++ rest)) = _
    have mode : shifted ('(' :: ((start addr).toList ++ rest)) = true := (read_start addr rest).2
    have prefix_ : strip ("(" ++ start addr).toList ('(' :: ((start addr).toList ++ rest)) = some rest :=
      strip_append ('(' :: (start addr).toList) rest
    simp only [readLane,mode,ite_true,prefix_,Option.bind_eq_bind,Option.some_bind]
    simp only [rest,offset,strip_append,bits,Option.some_bind]
    rfl

private def bar := " | "

def expression (addr : String) (lanes : List Lane) :=
  String.intercalate bar (lanes.map fun lane => withShift addr lane.index lane.shift)

private theorem cons (addr : String) (x : Lane) (more : xs ≠ []) :
    expression addr (x::xs) = withShift addr x.index x.shift ++ bar ++ expression addr xs :=
  Text.intercalate_cons bar _ _ (by simp [more])

private theorem size (addr : String) (xs : List Lane) : xs.length ≤ (expression addr xs).toList.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases last : xs = []
    · subst xs
      change 1 ≤ (withShift addr x.index x.shift).toList.length
      unfold withShift
      dsimp only
      split <;> simp [chars,start,String.toList]
    · rw [cons addr x last]
      simp only [chars,List.length_append,List.length_cons,show bar.toList.length=3 from rfl]
      omega

private def loop (addr : String) : Nat → List Char → Option (List Lane × List Char)
  | 0, _ => none
  | fuel+1, src => do
    let (lane,rest) ← readLane addr src
    let some next := strip bar.toList rest | return ([lane],rest)
    let (lanes,rest) ← loop addr fuel next
    return (lane :: lanes,rest)

/-- Read the left-associative bitwise OR of one or more lanes. -/
def readExpression (addr : String) (src : List Char) := loop addr src.length src

private theorem read_loop (addr : String) (xs : List Lane) (nonempty : xs ≠ [])
    (room : xs.length ≤ n) (stop : strip bar.toList rest = none) :
    loop addr n ((expression addr xs).toList ++ rest) = some (xs,rest) := by
  induction xs generalizing n with
  | nil => contradiction
  | cons x xs ih =>
    cases n with
    | zero => simp at room
    | succ n =>
      by_cases last : xs = []
      · subst xs
        change loop addr (n+1) ((withShift addr x.index x.shift).toList ++ rest) = _
        simp only [loop,first,Option.bind_eq_bind,Option.some_bind,stop]
        rfl
      · rw [cons addr x last]
        simp only [chars,List.append_assoc,loop,first,Option.bind_eq_bind,Option.some_bind,strip_append,
          ih last (by simpa using room)]
        rfl

theorem read_expression (addr : String) (xs : List Lane) (nonempty : xs ≠ [])
    (stop : strip " | ".toList rest = none) :
    readExpression addr ((expression addr xs).toList ++ rest) = some (xs,rest) := by
  exact read_loop addr xs nonempty (by rw [List.length_append]; have := size addr xs; omega) stop

end ViveProofs.Renderer.ByteIO
