-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.DHashMap.Basic

namespace Vive.Analysis.SilentReturns

abbrev Point := Nat × Nat

inductive Action where
  | ret (ok : Bool)
  | jump (pc : Nat)
  | tail (callee : Nat)

abbrev Graph := Point → Option Action

/-- A finite path to a return with no local or global effects. -/
inductive Path (code : Graph) : Point → Bool → Prop where
  | ret (source : code p = some (.ret b)) : Path code p b
  | jump (source : code p = some (.jump next)) (rest : Path code (p.1,next) b) : Path code p b
  | tail (source : code p = some (.tail callee)) (rest : Path code (callee,0) b) : Path code p b

private abbrev Answer (code : Graph) (p : Point) := Option { b : Bool // Path code p b }
private abbrev Memo (code : Graph) := Std.DHashMap Point (Answer code)

private structure Link (code : Graph) where
  source : Point
  target : Point
  extend : ∀ {b}, Path code target b → Path code source b

/-- Visit each point once. Pending cells stop cycles, and the heap worklist
    propagates the terminal answer without consuming the compiler's call stack. -/
private def resolve (code : Graph) (start : Point) (initial : Memo code) : Memo code := Id.run do
  let mut memo := initial
  let mut trail : List (Link code) := []
  let mut point := start
  while !(memo.contains point) do
    let here := point
    memo := memo.insert here none
    match h : code here with
    | some (.ret b) =>
      memo := memo.insert here (some ⟨b,.ret h⟩)
      break
    | some (.jump next) =>
      let target := (here.1,next)
      trail := ⟨here,target,fun rest => .jump h rest⟩ :: trail
      point := target
    | some (.tail callee) =>
      let target := (callee,0)
      trail := ⟨here,target,fun rest => .tail h rest⟩ :: trail
      point := target
    | _ => break
  for link in trail do
    let answer := (memo.get? link.target).join
    memo := memo.insert link.source (answer.map fun v => ⟨v.val,link.extend v.property⟩)
  return memo

private def memoize (size : Nat) (code : Graph) : Memo code := Id.run do
  let mut memo : Memo code := {}
  for id in [:size] do
    match code (id,0) with
    | some (.jump _) | some (.tail _) => memo := resolve code (id,0) memo
    | _ => pure ()
  return memo

private def entry (code : Graph) (memo : Memo code) (id : Nat) : Answer code (id,0) :=
  match h : code (id,0) with
  | some (.ret b) => some ⟨b,.ret h⟩
  | _ => (memo.get? (id,0)).join

def entries (size : Nat) (code : Graph) : Array (Option Bool) :=
  let memo := memoize size code
  Array.ofFn fun (i : Fin size) => (entry code memo i.val).map Subtype.val

/-- Every outcome published to codegen has a finite source path. -/
theorem entries_sound (id : Nat) (found : (entries size code)[id]? = some (some b)) :
    Path code (id,0) b := by
  simp only [entries,Array.getElem?_ofFn] at found
  split at found
  · cases h : entry code (memoize size code) id with
    | none => simp [h] at found
    | some v =>
      simp [h] at found
      exact found ▸ v.property
  · contradiction

end Vive.Analysis.SilentReturns
