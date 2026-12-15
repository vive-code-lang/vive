-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! The logical sequence of a borrowed word view starts at zero
    even if its backing starts elsewhere. Total uses the mathematical
    sum, count counts equal words, and find gives the first index. -/
namespace Vive.Core.Reference.Library.WordSpan

open Adapter
abbrev Span := Subarray UInt64
def items (xs : Span) := List.ofFn fun i : Fin xs.size => xs[i.val]
@[simp] theorem length (xs : Span) : (items xs).length = xs.size := List.length_ofFn
def get (xs : Span) (i : Nat) := xs[i]?.getD 0
theorem rest (xs : Span) (h : i < xs.size) : (items xs).drop i = get xs i :: (items xs).drop (i+1) := by
  rw [List.drop_eq_getElem_cons (show i < (items xs).length by simpa)]; simp [items,get,h]; rw [getElem?_pos xs i h]; rfl

inductive Operation where | total | count | find
  deriving DecidableEq
def Operation.name : Operation → String | .total => "total" | .count => "count" | .find => "find"
inductive Output where | value | tagIndex
def entry? (p : CheckedProc) : Option (Operation × Output) :=
  let slots : List (Ty × Bool) := p.decl.args.map fun x =>
    (if x.ty.intDomain? == some .word then .word else x.ty,x.live)
  match slots with
  | [(.span,true),(.word,false)] => some (.total,.value)
  | [(.span,true),(.word,true),(.word,false)] => some (.count,.value)
  | [(.span,true),(.word,true),(.named _ _,false)] => some (.find,.value)
  | [(.span,true),(.word,true),(.word,false),(.word,false)] => some (.find,.tagIndex)
  | _ => none

structure Request where
  xs : Span
  fits : xs.size < 2^64
  key : UInt64
  policy : RunPolicy
  mem : Memory

def sum (xs : List UInt64) := (xs.map UInt64.toNat).sum
def checked (n : Nat) := if n<2^64 then some n else none
def eval (q : Operation) (key : UInt64) (xs : List UInt64) (i n : Nat) := match q with
  | .total => checked (n+sum xs)
  | .count => some (n+xs.count key)
  | .find => (xs.idxOf? key).map (i+·)
def answer (q : Operation) (r : Request) := match q with
  | .total => checked (sum (items r.xs))
  | .count => some ((items r.xs).count r.key)
  | .find => (items r.xs).idxOf? r.key

theorem initial (q : Operation) (r : Request) : eval q r.key (items r.xs) 0 0 = answer q r := by
  cases q <;> simp [eval,answer]

theorem idxFit (xs : List UInt64) (h : xs.idxOf? key = some i) : i<xs.length := by
  induction xs generalizing i with
  | nil => contradiction
  | cons w xs ih =>
    rw [List.idxOf?_cons] at h
    split at h
    · cases h; simp
    · cases t : xs.idxOf? key <;> simp [t] at h
      have := ih t; simp; omega

theorem bounded (h : answer q r = some i) : i < 2^64 := by
  have cap := r.fits
  have size := length r.xs
  cases q
  · change checked (sum (items r.xs)) = some i at h
    unfold checked at h; split at h <;> cases h; assumption
  · have c := List.count_le_length (a := r.key) (l := items r.xs)
    cases h; omega
  · have lt := idxFit (items r.xs) h; omega

def form (q : Operation) (s k x : α) :=
  match q with | .total => #[s,x] | _ => #[s,k,x]
def args (q : Operation) (r : Request) := form q (words r.xs) (word r.key) none
def value (v : Option Nat) := v.map (Value.word ∘ Nat.toUInt64)
def foundValue : Option Nat → Value
  | none => .record [.word 0]
  | some i => .record [.word 1,.word i.toUInt64]
def ok (q : Operation) (v : Option Nat) := q == .find || v.isSome
def out (q : Operation) (r : Request) (v : Option Nat) :=
  form q (words r.xs) (word r.key) (if q = .find then some (foundValue v) else value v)
def spec (q : Operation) (r : Request) : Call :=
  let v := answer q r
  ⟨args q r,r.mem,r.policy,r.xs.size,ok q v,out q r v,r.mem⟩

/-- A caller may return its own found flag and index by matching the option. -/
abbrev Output.claim (q : Operation) : Output → Request → Call
  | .value => spec q
  | .tagIndex => fun r =>
    let v := answer q r
    {spec q r with args := #[words r.xs,word r.key,none,none]
                   out := #[words r.xs,word r.key,word (if v.isSome then 1 else 0),word (v.getD 0).toUInt64]}

abbrev Worker (p : Checked) (proc : CheckedProc) (q : Operation) := Implementation (spec q) p proc
structure Certificate (p : Checked) (proc : CheckedProc) where
  op : Operation
  output : Output
  formals : entry? proc = some (op,output)
  worker : Implementation (output.claim op) p proc

end Vive.Core.Reference.Library.WordSpan
