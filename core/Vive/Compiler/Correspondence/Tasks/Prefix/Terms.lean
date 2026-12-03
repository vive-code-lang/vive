-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Cells
import Vive.Compiler.Correspondence.Tasks.Partition.Tree

namespace Vive.Compiler.Correspondence.Tasks.Prefix
open Core Reference

/-- The task preflight operates on the original byte descriptor,
    unsigned input words and differences of checked endpoints. -/
inductive Term where
  | literal (v : UInt64)
  | input (i : Nat)
  | extent
  | sub (x y : Term)
  deriving DecidableEq

structure Values where
  base : ByteView
  input : Nat → UInt64
  views : Nat → ByteView := fun _ => base

def Term.get (v : Values) : Term → UInt64
  | .literal x => x
  | .input i => v.input i
  | .extent => v.base.length.toUInt64
  | .sub x y => x.get v - y.get v

inductive Cell where
  | bytes
  | reader (slot : Nat)
  | value (term : Term)
  deriving DecidableEq

def Cell.get (v : Values) : Cell → Reference.Value
  | .reader i => .byteView (v.views i)
  | .bytes => .byteView v.base
  | .value t => .word (t.get v)

abbrev Homes := Array (Option Cell)

def operand (s : Homes) : Arg → Option Term
  | .lit v => some (.literal v)
  | .reg i => match s[i]?.join with | some (.value x) => some x | _ => none

abbrev Knows (v : Values) := Tracks (fun x : Cell => some (x.get v))

theorem Knows.read (h : Knows v homes slots) (arg : operand homes a = some x) :
    readArg slots a = .ok (x.get v) := by
  cases a with
  | lit n => cases arg; rfl
  | reg i =>
    unfold operand at arg
    dsimp only at arg
    split at arg <;> cases arg
    rename_i x hit
    simp [readArg,liveAt,h.cell i _ hit,Cell.get,bind,Except.bind,pure,Except.pure]

theorem Knows.length {i : Nat} (h : Knows v homes slots) (hit : homes[i]?.join = some .bytes) :
    readLength slots i = .ok v.base.length := by
  simp [readLength,liveAt,h.cell i _ hit,Cell.get,bind,Except.bind,pure,Except.pure]

def initial (q : CheckedProc) (inputs root : Nat) : Homes :=
  (Array.range (q.decl.args.length+q.decl.locals.length)).map fun i =>
    if i = root then some .bytes else if i < inputs then some (.value (.input i)) else none

structure Provided (v : Values) (q : CheckedProc) (inputs root : Nat) (args : Slots) : Prop where
  count : args.size = q.decl.args.length
  parent : args[root]? = some (some (.byteView v.base))
  words : ∀ i < inputs, i ≠ root → args[i]? = some (some (.word (v.input i)))

theorem Provided.knows (h : Provided v q inputs root args) : Knows v (initial q inputs root) (entrySlots q args) := by
  constructor
  · simp [h.count,initial,entrySlots]
  · intro i x hit
    rw [initial,Array.getElem?_map] at hit
    cases get : (Array.range (q.decl.args.length+q.decl.locals.length))[i]? <;> simp [get] at hit
    have same := (Array.getElem?_eq_some_iff.mp get).2
    simp at same
    subst_vars
    split at hit
    · rename_i eq
      cases hit
      subst_vars
      exact Partition.entered h.parent
    · rename_i ne
      split at hit
      · rename_i input
        cases hit
        exact Partition.entered (h.words _ input ne)
      · contradiction

end Vive.Compiler.Correspondence.Tasks.Prefix
