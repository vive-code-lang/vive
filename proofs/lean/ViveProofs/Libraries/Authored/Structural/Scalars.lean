-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Structural.Model
import Vive.Core.Reference.Library.Collection.Reader

/-! A shared model for the word and octet workers. The selected
    octet helpers widen each input before folding or comparing the words. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Structural
open Reference Reference.Library IndexedSort
open StructuralKeys (Plan Relation)

namespace Scalars
open Collection
def plan (byte : Bool) : Plan := .atom (if byte then .octet else .word)
def symbol (byte : Bool) (name : String) := if byte then octet (arg name) else bits (arg name)
def parameter (byte shared : Bool) (name : String) :=
  let x := symbol byte name
  if shared then x.ref else x
def number (byte : Bool) (name : String) := if byte then Octet.wide (arg name) else arg name
private def state := arg "state"
def folding (byte shared : Bool) : Collection.Contract :=
  let x := parameter byte shared "left"
  let hash := .bin .mul (.bin .xor state (number byte "left")) (.lit StructuralKeys.Fold.factor)
  ⟨fill [x,bits state],success (fill [x,bits hash])⟩
def comparing (byte shared : Bool) (op : Relation) : Collection.Contract :=
  let x := parameter byte shared "left"
  let y := parameter byte shared "right"
  let a := number byte "left"
  let b := number byte "right"
  let inputs := fill [x,y,bits state]
  let out (v : Scalar) := success (fill [x,y,bits v])
  let eql := Question.cmp .eq a b
  match op with
  | .order => ⟨inputs,out (.bin .order a b)⟩
  | .equality =>
    if shared then ⟨inputs,.branch eql (out 1) (out 0)⟩
    else ⟨fill [x,y],.branch eql (success (fill [x,y])) (refuse (fill [x,y]))⟩

def values (r : Structural.Input k) (y : Value) : Collection.Input where
  policy := r.policy
  mem := r.mem
  scalar s := if s == "left" then IndexedSort.Keys.value r.value else if s == "right" then IndexedSort.Keys.value y else r.state

variable {byte shared : Bool}
theorem key (x : Collection.Input) (h : (plan byte).Ready v) (e : x.scalar name=IndexedSort.Keys.value v) :
    Collection.value x (symbol byte name) = v ∧ evaluate x (number byte name) = IndexedSort.Keys.value v := by
  cases byte
  · obtain ⟨n,rfl⟩ := h
    change Value.word (x.scalar name) = _ ∧ (x.scalar name)=_
    rw [e]; exact ⟨rfl,rfl⟩
  · obtain ⟨n,rfl⟩ := h
    change Value.octet (x.scalar name).toUInt8 = _ ∧ (x.scalar name).toUInt8.toUInt64=_
    change x.scalar name=n.toUInt64 at e
    rw [e]; simp [IndexedSort.Keys.value,Objects.Scalar.raw]

theorem argument (x : Collection.Input) (h : Collection.value x (symbol byte name) = v) :
    Collection.value x (parameter byte shared name) = held shared v := by
  cases shared
  · exact h
  · exact congrArg Value.reference h
def hashCall (b : Bool) (r : Structural.Input (plan byte)) : Adapter.Call :=
  ⟨unary b r.value r.state,r.mem,r.policy,0,true,unary b r.value ((plan byte).fold r.value r.state),r.mem⟩
private theorem folded (byte) (v) (n) : (plan byte).fold v n = StructuralKeys.update n (IndexedSort.Keys.value v) := by
  cases byte <;> rfl
theorem hash (r : Structural.Input (plan byte)) :
    (folding byte shared).spec (values r r.value) = hashCall shared r := by
  let x := values r r.value
  obtain ⟨left,v⟩ := key x r.live (name:="left") rfl
  have l := argument (shared:=shared) x left
  let src := Collection.value x (parameter byte shared "left")
  change Adapter.Call.mk #[some src,word r.state] _ _ 0 true
    #[some src,word (StructuralKeys.update r.state (evaluate x (number byte "left")))] _ = _
  unfold src
  rw [l,v,hashCall,folded]
  cases shared <;> rfl
def fold? (p : Checked) (q : CheckedProc) (byte shared : Bool) : Option (Verified (fold shared (plan byte)) p q) := do
  let c ← (folding byte shared).certify? p q
  return ⟨fun r => by
    have h := c.executes (values r r.value)
    rw [hash] at h
    exact ⟨_,_,_,_,h,rfl,rfl,rfl⟩⟩
end Scalars
end Structural

end ViveProofs.Libraries.Authored
