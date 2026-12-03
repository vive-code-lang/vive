-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CByteIO
import ViveProofs.Renderer.ByteIO.Layout
import ViveProofs.Renderer.ByteIO.Expression

/-! Portable element loads and stores, including their assignment
    and termination as complete C statements. -/
namespace ViveProofs.Renderer.ByteIO
open Vive.Core

open Text.Fields (strip strip_append number number_prefix)

private theorem chars (x y : String) : (x++y).toList = x.toList ++ y.toList := rfl

theorem nonempty (l : ByteLayout) : lanes l ≠ [] := by
  have := (width l).1
  simp [lanes]
  omega

theorem expression_eq (l : ByteLayout) (addr : String) : Native.readValue l addr = expression addr (lanes l) := by
  unfold Native.readValue expression lanes
  rw [List.map_map]
  rfl

def readStatement (addr text : String) : Option (List Lane) := do
  let src ← strip "    uint64_t value = ".toList text.toList
  let (xs,[';']) ← readExpression addr src | none
  return xs

def loadLine (l : ByteLayout) (addr : String) := "    uint64_t value = " ++ Native.readValue l addr ++ ";"

theorem read_statement (l : ByteLayout) (addr : String) : readStatement addr (loadLine l addr) = some (lanes l) := by
  have got := read_expression addr (lanes l) (nonempty l) (rest := ";".toList) (by decide)
  simp only [loadLine,expression_eq,readStatement,chars,List.append_assoc,strip_append,got,
    Option.bind_eq_bind,Option.some_bind]
  rfl

private def start (addr : String) := "    (" ++ addr ++ ")["
private def target := " = (uint8_t)"
private def right := "(value >> "

def storeStatement (addr text : String) : Option Lane := do
  let src ← strip (start addr).toList text.toList
  let (i,after) ← number ']' src
  let src ← strip target.toList after
  if src == "value;".toList then return ⟨i,0⟩
  let src ← strip right.toList src
  let (n,[';']) ← number ')' src | none
  return ⟨i,n⟩

private def shifted (bits : Nat) := if bits == 0 then "value" else right ++ toString bits ++ ")"
def storeLine (addr : String) (lane : Lane) : String :=
  start addr ++ toString lane.index ++ "] = (uint8_t)" ++ shifted lane.shift ++ ";"

theorem store_statement (addr : String) (lane : Lane) : storeStatement addr (storeLine addr lane) = some lane := by
  have got := number_prefix (stop := ']') (by decide) lane.index
  simp only [storeStatement,storeLine,chars,List.append_assoc,strip_append,Option.bind_eq_bind,Option.some_bind]
  simp only [show "] = (uint8_t)".toList = ']' :: target.toList from rfl,List.cons_append,got,
    Option.some_bind,strip_append]
  rcases lane with ⟨i,bits⟩
  by_cases zero : bits = 0
  · subst bits
    rfl
  · have next := number_prefix (stop := ')') (by decide) bits [';']
    have distinct (cs : List Char) : (right.toList ++ cs == "value;".toList) = false := by rfl
    simp only [shifted,beq_iff_eq,zero,ite_false,chars,List.append_assoc]
    rw [if_neg (beq_eq_false_iff_ne.mp (distinct _))]
    simp only [strip_append,Option.some_bind,show ")".toList ++ ";".toList = [')',';'] from rfl,next]
    rfl

theorem list_statement (addr : String) (xs : List Lane) :
    ((xs.map (storeLine addr)).mapM (storeStatement addr)) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.mapM_cons,store_statement,ih]; rfl

def storeLines (l : ByteLayout) (addr : String) : List String := (lanes l).map (storeLine addr)

theorem store_head (addr : String) (x : Lane) : (storeLine addr x).toList.head? = some ' ' := rfl

end ViveProofs.Renderer.ByteIO
