-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Calls.Runs
import ViveProofs.Grammar.Layout.Rules

/-! Calls distinguish bracketed operands from executable rows. The
    offside grammar still distinguishes named and literal loop heads. -/
namespace ViveProofs.Parser.Layout.Calls
open Vive.Surface
open Vive.Surface.Frame.Logical.Calls
open Grammar.Layout (afterPlain afterBinder tableStart)

/-- Square brackets still open immediately before a token. -/
def depth (ts : Array Token) : Nat → Nat
  | 0 => 0
  | i+1 => if ts[i]!.text == "[" then depth ts i + 1 else
      if ts[i]!.text == "]" then depth ts i - 1 else depth ts i

private theorem scanned (ts : Array Token) (i : Nat) (out : Array Bool) (size : out.size = i)
    (prev : ∀ j < i, out[j]? = some (depth ts j != 0)) :
    ∀ j < ts.size, (bracketSites.scan ts i (depth ts i) out)[j]? = some (depth ts j != 0) := by
  rw [bracketSites.scan]
  split
  · rename_i live
    have next := scanned ts (i+1) (out.push (depth ts i != 0)) (by simp [size]) (by
      intro j h
      rw [Array.getElem?_push,size]
      split
      · subst j; rfl
      · exact prev j (by omega))
    simpa only [depth,getElem!_pos ts i live] using next
  · intro j h
    exact prev j (by omega)
termination_by ts.size-i

theorem sites (ts : Array Token) (i : Nat) (live : i < ts.size) :
    (bracketSites ts)[i]?.getD false = (depth ts i != 0) := by
  unfold bracketSites
  split
  · have hit := scanned ts 0 (Array.emptyWithCapacity ts.size) rfl (by simp) i live
    simp only [depth] at hit
    rw [hit]; rfl
  · rename_i no
    have closed : ∀ j ≤ ts.size, depth ts j = 0 := by
      intro j h
      induction j with
      | zero => rfl
      | succ j ih =>
        have ready : j < ts.size := by omega
        have key := Array.any_eq_false.mp (Bool.eq_false_iff.mpr no) j ready
        simp [depth,getElem!_pos ts j ready,key,ih (by omega)]
    simp [closed i (by omega)]

/-- Before the separator, a bare "in" is a binder only at a required name. -/
inductive Binders : Token → List Token → Prop where
  | stop (ready : ¬nameFollows prev) : Binders prev []
  | more (name : t.text ≠ "in" ∨ nameFollows prev) (tail : Binders t xs) : Binders prev (t :: xs)

theorem plain (opening : (name : Token).text ≠ "(") (body : Binders name params)
    (mark : (in_ : Token).text = "in") :
    afterBinder (next :: name :: params ++ in_ :: rest) = in_ :: rest := by
  suffices afterPlain (name :: params ++ in_ :: rest) = in_ :: rest by simpa [afterBinder,opening]
  clear opening
  induction body with
  | stop ready => simp [afterPlain,mark,ready]
  | more name _ ih => cases name <;> simp_all [afterPlain]

theorem tuple (opening : (op : Token).text = "(") (body : ∀ t ∈ params, (t : Token).text ≠ ")")
    (closing : (close : Token).text = ")") :
    afterBinder (next :: op :: params ++ close :: rest) = rest := by
  have contents : ∀ t ∈ params, (t : Token).text != ")" := fun t mem => by simp [body t mem]
  simp [afterBinder,opening,List.dropWhile_append_of_pos contents,closing]

theorem named (opening : (op : Token).text = "(") (body : ∀ t ∈ params, (t : Token).text ≠ ")")
    (closing : (close : Token).text = ")") (group : (source : Token).text ≠ "[") :
    tableStart head (next :: op :: params ++ close :: mark :: source :: rest) = false := by
  rw [tableStart,tuple opening body closing]
  simp [group]

end ViveProofs.Parser.Layout.Calls
