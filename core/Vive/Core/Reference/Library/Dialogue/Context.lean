-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Provider.Invocation

/-! A symbolic argument can refer to an earlier invocation's result.
    Index zero refers to the most recent answer. Binding a new answer
    preserves the values already held by the caller. -/
namespace Vive.Core.Reference.Library.Dialogue

open Adapter (Structured Number Symbol Payload Fields)

abbrev Key := Nat × Nat
/-- Arithmetic on word values supplied to the selected invocation.
    A bound reply shifts older input names by one frame. -/
inductive Scalar where
  | slot (key : Key)
  | lit (value : UInt64)
  | add (lhs rhs : Scalar)
  | sub (lhs rhs : Scalar)
  | shr (lhs rhs : Scalar)
  | select (f : IR.Cmp) (lhs rhs yes no : Scalar)
  | admitted
  deriving DecidableEq, Repr

instance : Coe Key Scalar := ⟨Scalar.slot⟩

def Scalar.shift : Scalar → Scalar
  | .slot (n,i) => .slot (n+1,i)
  | .add x y => .add x.shift y.shift
  | .sub x y => .sub x.shift y.shift
  | .shr x y => .shr x.shift y.shift
  | .select f u v a b => .select f u.shift v.shift a.shift b.shift
  | x => x

def Scalar.of : Number Scalar → Scalar
  | .lit x => .lit x
  | .ref s => s

abbrev Cell := Symbol Scalar (Payload Scalar Key)
abbrev Cells := Structured Scalar Key

structure Env where
  values : Nat → Slots
  mem : Memory
  policy : RunPolicy

def Env.bind (e : Env) (answer : Slots) (mem : Memory) : Env :=
  {e with mem, values := fun | 0 => answer | n+1 => e.values n}

def Env.initial (inputs : Slots) (mem : Memory) (policy : RunPolicy) : Env :=
  ⟨fun | 0 => inputs | _ => #[],mem,policy⟩

private def value (e : Env) (k : Key) := ((e.values k.1)[k.2]!).getD (.word 0)
private def scalar (e : Env) (k : Key) : UInt64 := match value e k with | .word w => w | _ => 0

def Scalar.eval (e : Env) : Scalar → UInt64
  | .slot k => scalar e k
  | .lit x => x
  | .add x y => IR.Bin.add.eval (x.eval e) (y.eval e)
  | .sub x y => IR.Bin.sub.eval (x.eval e) (y.eval e)
  | .shr x y => IR.Bin.shr.eval (x.eval e) (y.eval e)
  | .select f u v a b => if f.eval (u.eval e) (v.eval e) then a.eval e else b.eval e
  | .admitted => if e.policy.admitParallel then 1 else 0

private theorem Scalar.prior (x : Scalar) : x.shift.eval (e.bind slots m) = x.eval e := by
  induction x <;> first | rfl | simp only [shift,eval, *]

def parameters (e : Env) : Adapter.Env Scalar Key where
  scalar := Scalar.eval e
  object := value e
  policy := e.policy
  memory := fun _ => e.mem

abbrev world := Adapter.World.structured parameters

abbrev Env.slots (e : Env) (s : Cells) := (world e).slots s

theorem Env.extract (e : Env) (s : Cells) :
    e.slots (s.extract 0 n) = (e.slots s).extract 0 n := by
  apply Array.toList_inj.mp
  simp [slots,Adapter.Env.slots]

theorem Env.publicSlots (e : Env) (s : Cells) (n : Nat) :
    Prefix (e.slots (s.extract 0 n)) (e.slots s) := by
  simp [e.extract,Prefix]

def shiftNumber : Number Scalar → Number Scalar
  | .lit w => .lit w
  | .ref x => .ref x.shift

mutual
  def shiftPayload : Payload Scalar Key → Payload Scalar Key
    | .atom (level,i) => .atom (level+1,i)
    | .word n => .word (shiftNumber n)
    | .ref p => .ref (shiftPayload p)
    | .record fs => .record (shiftFields fs)

  def shiftFields : Fields Scalar Key → Fields Scalar Key
    | .nil => .nil
    | .cons p ps => .cons (shiftPayload p) (shiftFields ps)
end

def shift : Cell → Cell
  | .word n => .word (shiftNumber n)
  | .object p => .object (shiftPayload p)
  | other => other

def shifted (s : Cells) := s.map shift

variable {e : Env}

private theorem number (n) :
    (parameters (e.bind reply m)).number (shiftNumber n) = (parameters e).number n := by
  cases n with
  | lit _ => rfl
  | ref x => exact x.prior

mutual
  private theorem payload : (p : Payload Scalar Key) →
      (shiftPayload p).value (parameters (e.bind reply m)) = p.value (parameters e)
    | .atom _ => rfl
    | .word n => congrArg Value.word (number n)
    | .ref p => congrArg Value.reference (payload p)
    | .record fs => congrArg Value.record (fields fs)

  private theorem fields : (f : Fields Scalar Key) →
      (shiftFields f).values (parameters (e.bind reply m)) = f.values (parameters e)
    | .nil => rfl
    | .cons p ps => by
      simp only [shiftFields,Fields.values]
      rw [payload,fields]
end

@[simp] theorem carry (x : Cell) : (world (e.bind reply m)).value (shift x) = (world e).value x := by
  cases x
  case word n => exact congrArg (fun w => some (Value.word w)) (number n)
  case object p => exact congrArg some (payload p)
  all_goals rfl

@[simp] theorem Env.shifted (e : Env) (s : Cells) :
    (e.bind reply m).slots (Dialogue.shifted s) = e.slots s := by
  simp [slots,Dialogue.shifted,Adapter.Env.slots,Function.comp_def]

def wordAt (level i : Nat) : Cell := .word (.ref (level,i))
def itemAt (level i : Nat) : Cell := .object (.atom (level,i))

theorem answer_word {reply : Slots} (h : reply[i]! = some (.word w)) :
    (world (e.bind reply m)).value (wordAt 0 i) = some (.word w) := by
  change some (Value.word (scalar (e.bind reply m) (0,i))) = _
  simp [scalar,value,Env.bind,h]

theorem answer_item {reply : Slots} (h : reply[i]! = some v) :
    (world (e.bind reply m)).value (itemAt 0 i) = some v := by
  change some (value (e.bind reply m) (0,i)) = _
  simp [value,Env.bind,h]

end Vive.Core.Reference.Library.Dialogue
