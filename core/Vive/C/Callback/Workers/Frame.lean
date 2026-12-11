-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Code
import Vive.C.Views.Memory

/-! Operational storage for each parsed worker. Uninitialized objects can be passed by address. Evaluating their value fails. Word arithmetic wraps modulo 2^64, and a descriptor exposes its size_t extent. Pointer actuals denote disjoint cells of the suspended caller, restored at every return. -/
namespace Vive.C.Callback.Workers

inductive Cell (W V : Type)
  | vacant
  | loan (source : Nat)
  | word (val : W)
  | bytes (view : V)
  deriving Repr, DecidableEq, Inhabited

def Cell.stage (value : Option W) : Cell W V := value.elim .vacant .word

def Cell.live : Cell W V → Bool
  | .vacant => false
  | _ => true

def Cell.word? : Cell W V → Option W
  | .word val => some val
  | _ => none

@[simp] theorem Cell.word?_stage (v : Option W) : (Cell.stage v : Cell W V).word? = v := by
  cases v <;> rfl

def Cell.bytes? : Cell W V → Option V
  | .bytes val => some val
  | _ => none

abbrev Store W V := Nat → Cell W V
abbrev Slots W V := List (Cell W V)
/-- Within one activation a local loan names the current cell of
    its referent. Passing it by value captures that cell for a
    synchronous, read-only borrower. -/
def Cell.home? : Cell W V → Option Nat | .loan i => some i | _ => none
def peek (s : Store W V) (i : Nat) := s ((s i).home?.getD i)

def init (params : Slots W V) : Store W V := fun i => params[i]?.getD .vacant
def put (s : Store W V) (dst : Nat) (c : Cell W V) : Store W V := fun i => if i = dst then c else s i
def gather (s : Store W V) (n : Nat) := (List.range n).map s

structure Algebra (W V : Type) where
  word : UInt64 → W
  length : V → W
  plus : W → W → W
  times : W → W → W
  test : Predicate → W → W → Option Bool

def concrete : Algebra UInt64 Views.Descriptor := ⟨id,Views.Descriptor.len,(·+·),(·*·),fun p x y => some (p.holds x y)⟩

def Term.eval (a : Algebra W V) (s : Store W V) : Term → Option W
  | .word n => some (a.word n)
  | .length i => (s i).bytes?.map a.length
  | .cell i => (peek s i).word?
  | .plus x y => do return a.plus (←x.eval a s) (←y.eval a s)
  | .times x y => do return a.times (←x.eval a s) (←y.eval a s)

def branch (a : Algebra W V) (s : Store W V) (p : Predicate) (x y : Term) := do
  a.test p (←x.eval a s) (←y.eval a s)

def assign (a : Algebra W V) (s : Store W V) : List Assignment → Option (Store W V)
  | [] => some s
  | (dst,x)::xs => do assign a (put s dst (.word (←x.eval a s))) xs

abbrev Passing := List (Bool × Nat)

def isolated (s : Store W V) (args : Passing) :=
  args.all fun (ptr,i) => match (s i).home? with
    | none => true
    | some src => !ptr && !args.contains (true,src)

def pass (s : Store W V) : Passing → Option (Slots W V)
  | [] => some []
  | (ptr,i)::rest => if ptr || (peek s i).live then (pass s rest).map (peek s i :: ·) else none

def retain (s : Store W V) : Passing → Slots W V → Option (Store W V)
  | [],[] => some s
  | (ptr,i)::rest,c::cs => retain (if ptr then put s i c else s) rest cs
  | _,_ => none

def Call.passing (c : Call) := addresses c.args

structure Return (W V : Type) where
  status : Status
  slots : Slots W V
  deriving Repr, DecidableEq

structure Leaf (W V : Type) where
  symbol : String
  slots : Slots W V
  returned : Return W V
  deriving Repr, DecidableEq

structure Answer (W V : Type) where
  returned : Return W V
  events : List (Leaf W V)
  deriving Repr, DecidableEq

def Answer.host (id : String) (args : Slots W V) (r : Return W V) : Answer W V := ⟨r,[⟨id,args,r⟩]⟩
def Answer.join (u v : Answer W V) : Answer W V := ⟨v.returned,u.events ++ v.events⟩

abbrev Host W V := String → List Mode → Slots W V → Option (Return W V)
def pure_ : Host W V := fun _ _ _ => none

/-- The two-slot union stores its discriminant and the active payload.
    An unguarded read requires the indicated arm to be active. -/
def extract (a : Algebra W V) (s : Store W V) (tagSlot : Nat) (tag : UInt64) (dst : Nat) (yes : String) (no : Option String) :
    Option (String × Store W V) := do
  if ←branch a s .eq (.cell tagSlot) (.word tag) then
    return (yes,←assign a s [(dst,.cell (tagSlot+1))])
  return (←no,s)

end Vive.C.Callback.Workers
