import Vive.Values.IR.Program

/-! A graph of modulo-32 expressions. A word retains all 64 bits while
    concrete. A symbolic word records whether its high bits are zero.
    Operations that need unavailable high bits decline. -/
namespace Vive.Values.WordCircuit

inductive Gate where
  | add | xor | band | bor | shl | shr
  deriving BEq, Hashable, Inhabited

inductive Lane where
  | literal (value : UInt32)
  | node (id : Nat)
  deriving BEq, Hashable, Ord, DecidableEq, Inhabited

inductive Node where
  | input (index : Nat)
  | gate (op : Gate) (left right : Lane)
  deriving BEq, Hashable, Inhabited

structure Graph where
  nodes : Array Node := #[]
  ids : Std.HashMap Node Nat := {}

abbrev Build := StateT Graph Option

/-- Intern an input or gate once and keep earlier IDs stable. -/
def intern (node : Node) : Build Lane := modifyGetThe Graph fun g =>
  let entry := g.ids.getThenInsertIfNew? node g.nodes.size
  match entry.1 with
  | some i => (.node i,{ g with ids := entry.2 })
  | none => (.node g.nodes.size,⟨g.nodes.push node,entry.2⟩)

inductive Word where
  | constant (value : UInt64)
  | symbolic (lowBits : Lane) (zeroHigh : Bool)
  deriving Inhabited

def Word.low : Word → Lane
  | .constant x => .literal x.toUInt32
  | .symbolic low _ => low

def Word.exact : Word → Option UInt64
  | .constant x => some x
  | .symbolic .. => none

def Word.narrow : Word → Bool
  | .constant x => x.toNat < 2^32
  | .symbolic _ known => known

def literal (x : UInt64) : Build Word := pure (.constant x)

def input (i : Nat) : Build Word := do
  return .symbolic (← intern (.input i)) true

private def fromLow (low : Lane) (narrow : Bool) : Word :=
  match low, narrow with
  | .literal x, true => .constant x.toUInt64
  | _, _ => .symbolic low narrow

def Gate.eval : Gate → UInt32 → UInt32 → UInt32
  | .add, a, b => a+b
  | .xor, a, b => a ^^^ b
  | .band, a, b => a &&& b
  | .bor, a, b => a ||| b
  | .shl, a, b => a <<< b
  | .shr, a, b => a >>> b

/-- Build a modulo-32 gate. Shifts preserve operand order, while the other
    gates intern their operands in a common order. -/
def Gate.build (op : Gate) (x y : Lane) : Build Lane := do
  if let .literal a := x then
    if let .literal b := y then return .literal (op.eval a b)
  match op with
  | .shl | .shr => return ← intern (.gate op x y)
  | .band =>
    if x == .literal 0 || y == .literal 0 then return .literal 0
    if x == y || y == .literal 0xffffffff then return x
    if x == .literal 0xffffffff then return y
  | .bor =>
    if x == y then return x
    if x == .literal 0xffffffff || y == .literal 0xffffffff then return .literal 0xffffffff
  | .xor =>
    if x == y then return .literal 0
  | .add => pure ()
  if x == .literal 0 then return y
  if y == .literal 0 then return x
  intern (if compare x y == .gt then .gate op y x else .gate op x y)

private def shift (left : Bool) (a : Word) (b : UInt64) : Build Word := do
  let n := (b % 64).toNat
  if n == 0 then return a
  if !left && !a.narrow then failure
  if n ≥ 32 then return fromLow (.literal 0) (!left)
  let op := if left then Gate.shl else Gate.shr
  let low ← op.build a.low (.literal n.toUInt32)
  return fromLow low (!left)

def binary (op : Bin) (a b : Word) : Build Word := do
  if let .constant x := a then
    if let .constant y := b then return .constant (op.eval x y)
  match op with
  | .add =>
    if a.exact == some 0 then return b
    if b.exact == some 0 then return a
    return fromLow (← Gate.add.build a.low b.low) false
  | .band => return fromLow (← Gate.band.build a.low b.low) (a.narrow || b.narrow)
  | .bor => return fromLow (← Gate.bor.build a.low b.low) (a.narrow && b.narrow)
  | .xor => return fromLow (← Gate.xor.build a.low b.low) (a.narrow && b.narrow)
  | .shl | .shr =>
    let some n := b.exact | failure
    shift (match op with | .shl => true | _ => false) a n
  | _ => failure

/-- Computing only the low lane for a commutative gate builds exactly the
    same graph as the full symbolic operation. -/
theorem binary_low_gate (op : Bin) (gate : Gate) (a b : Lane) (na nb : Bool)
    (kind : (op = .add ∧ gate = .add) ∨ (op = .band ∧ gate = .band) ∨
            (op = .bor ∧ gate = .bor) ∨ (op = .xor ∧ gate = .xor)) :
    (do return (← binary op (.symbolic a na) (.symbolic b nb)).low : Build Lane) =
      gate.build a b := by
  have low (x : Lane) (n : Bool) : (fromLow x n).low = x := by
    cases x <;> cases n <;> simp [fromLow, Word.low]
  have symbolic (x : Lane) (n : Bool) : (Word.symbolic x n).low = x := rfl
  rcases kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [binary, Word.exact, Word.narrow, symbolic, low]

def truncate (x : Word) : Build Word := pure (fromLow x.low true)

end Vive.Values.WordCircuit

