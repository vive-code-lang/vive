-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Repeat.Reader
import Vive.Core.Reference.Library.BufferRepeat.Worker
import Vive.Core.Reference.Library.Collection.Delegate
import Vive.Core.Reference.Library.Adapter.Forward

/-! Both constructors preserve their inputs and fill one vacant result.
    Follow the caller and its adapters to the actual repetition loop. -/
namespace Vive.Core.Reference.Library
open Adapter
variable [DecidableEq Instr]

private def construction (c : Call) : Env Empty Empty where
  scalar x := nomatch x
  object x := nomatch x
  policy := c.policy
  memory i := if i=0 then c.initial else c.final
  units := c.units
  saved := c.out

namespace Collection.Cloning.Repeat

/-- The caller supplies the count, including the default of one copy. -/
def fixed (n : UInt64) (s : Boundary.Slice) : Call :=
  let r : Request := ⟨s,n⟩
  ⟨#[r.arg,none],s.mem,s.policy,r.work,r.ok,#[r.arg,r.out],r.after⟩

private def given (n : UInt64) (p : Checked) : Cases (fixed n) Bool Empty Empty p where
  all := [false,true]
  covers := by decide
  classify s := (fixed n s).ok
  pattern b := ⟨#[.saved 0,.vacant],b,#[.saved 0,.saved 1],1⟩
  world _ s := construction (fixed n s.val)
  meaning b s := by rcases s with ⟨s,rfl⟩;rfl
  reader b := {
    worker := Delegate.service 0
      ⟨#[.saved 0,.word (.lit n),.vacant],b,#[.saved 0,.word (.lit n),.saved 1],1⟩
      (fun s => ⟨s.val,n⟩) (fun _ => Nat.le_refl _) (by rintro ⟨s,rfl⟩;rfl) (read? p) }

private def copiesRule (model input : String) (spec : I → Call)
    (read : ∀ p q, Option (Implementation spec p q)) :=
  Raw.rule ("Collection.Cloning.Repeat." ++ model) ("A slice of fewer than 2^64 copyable residents and " ++ input)
    "Returns the ordered concatenation of the requested copies with exact capacity"
    "A length overflow refuses before allocation. A denial leaves the result vacant."
    "Retains the source and accounts for the request and any acquired storage"
    "singleton copies or prefix doubling rounds" spec read

def fromSlice := (copiesRule "Request.spec" "a word count" Request.spec read?).forward {width:=3} (fun _ => rfl)

def method (q : CheckedProc) : Raw.Contract :=
  match (q.code[0]? : Option Instr) with
  | some (.step (.set 2 (.lit n)) ..) => copiesRule "fixed" s!"a fixed count of {n}" (fixed n) (fun p => (given n p).certify?)
  | _ => fromSlice

end Collection.Cloning.Repeat

namespace BufferRepeat.Filled

structure Request (wordCopy : Bool) where
  n : UInt64
  value : Value
  ready : Seed wordCopy value
  policy : RunPolicy
  mem : Memory

def Request.slots (x : Request wordCopy) (dst : Option Value := none) : Slots :=
  #[word x.n,some x.value,dst]

def Request.spec (x : Request wordCopy) : Call :=
  let r := Reference.request x.policy x.mem x.n.toNat
  ⟨x.slots,x.mem,x.policy,0,r.1,x.slots (result none r.1 x.n x.value),r.2⟩

private def workerSpec (x : Request w) : Call :=
  let s := x.spec
  {s with args := args none x.n x.value, out := args (result none s.ok x.n x.value) x.n x.value}

private def worker? (p : Checked) (w : Bool) (q : CheckedProc) :
    Option (Implementation (workerSpec (w:=w)) p q) := do
  let h ← body? q (code w) 4
  return ⟨⟨391,0⟩,fun x => Worker.bounded h.down x.ready⟩

private def choices (w : Bool) (p : Checked) : Cases (Request.spec (wordCopy:=w)) Bool Empty Empty p where
  all := [false,true]
  covers := by decide
  classify x := x.spec.ok
  pattern b := ⟨#[.saved 0,.saved 1,.vacant],b,#[.saved 0,.saved 1,.saved 2],1⟩
  world _ x := construction x.val.spec
  meaning b x := by rcases x with ⟨x,rfl⟩; rfl
  reader b := {
    worker := Collection.Delegate.service (spec:=workerSpec) 0
      ⟨#[.vacant,.saved 0,.saved 1],b,#[.saved 2,.saved 0,.saved 1],1⟩
      (·.val) (fun _ => Nat.le_refl _) (by rintro ⟨x,rfl⟩;rfl) (worker? p w) }

def method (wordCopy : Bool) :=
  Raw.rule "BufferRepeat.Filled.Request.spec" "A word count and a copyable seed"
    "Returns a vector of copies of the seed, with length and capacity equal to the count"
    "A refused allocation leaves the result vacant"
    "Retains the count and seed. Zero length needs no allocation." "constant"
    (Request.spec (wordCopy:=wordCopy)) (fun p => (choices wordCopy p).certify?)

end BufferRepeat.Filled

end Vive.Core.Reference.Library
