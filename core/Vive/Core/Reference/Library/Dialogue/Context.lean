-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Provider.Invocation

/-! A symbolic argument can refer to an earlier invocation's result.
    Index zero refers to the most recent answer. Binding a new answer
    preserves the values already held by the caller. -/
namespace Vive.Core.Reference.Library.Dialogue

open Adapter (Structured Number Symbol Payload Fields)

abbrev Key := Nat × Nat
abbrev Cell := Symbol Key (Payload Key Key)
abbrev Cells := Structured Key Key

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

def parameters (e : Env) : Adapter.Env Key Key where
  scalar := scalar e
  object := value e
  policy := e.policy
  memory := fun _ => e.mem

abbrev world := Adapter.World.structured parameters

abbrev Env.slots (e : Env) (s : Cells) := (world e).slots s

def shiftNumber : Number Key → Number Key
  | .lit w => .lit w
  | .ref (level,i) => .ref (level+1,i)

mutual
  def shiftPayload : Payload Key Key → Payload Key Key
    | .atom (level,i) => .atom (level+1,i)
    | .word n => .word (shiftNumber n)
    | .ref p => .ref (shiftPayload p)
    | .record fs => .record (shiftFields fs)

  def shiftFields : Fields Key Key → Fields Key Key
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
  cases n <;> rfl

mutual
  private theorem payload : (p : Payload Key Key) →
      (shiftPayload p).value (parameters (e.bind reply m)) = p.value (parameters e)
    | .atom _ => rfl
    | .word n => congrArg Value.word (number n)
    | .ref p => congrArg Value.reference (payload p)
    | .record fs => congrArg Value.record (fields fs)

  private theorem fields : (f : Fields Key Key) →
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
