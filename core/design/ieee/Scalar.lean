import Reference
import Vive.Values.Syntax

/-! A checked, straight-line scalar region. A register's type is part of its
    index. A typed instruction cannot read a word or a different precision
    where an f32 operand is required. -/
namespace Vive.IEEE.Scalar

inductive Kind where | word | fp (p : Precision)
  deriving DecidableEq, Repr

def Kind.Value : Kind → Type
  | .word => UInt64
  | .fp p => Raw p

inductive Values : List Kind → Type
  | nil : Values []
  | cons {t ts} (value : t.Value) (rest : Values ts) : Values (t :: ts)

inductive Register : List Kind → Kind → Type
  | here {t ts} : Register (t :: ts) t
  | next {t u ts} (prior : Register ts t) : Register (u :: ts) t

def Register.read : Register Γ t → Values Γ → t.Value
  | .here, .cons value _ => value
  | .next prior, .cons _ rest => prior.read rest

def Register.depth : Register Γ t → Nat
  | .here => 0
  | .next r => r.depth+1

inductive Operand (Γ : List Kind) : Kind → Type
  | register (reg : Register Γ t) : Operand Γ t
  | literal (word : UInt64) : Operand Γ .word

def Operand.read {t : Kind} : Operand Γ t → Values Γ → t.Value
  | .register reg, s => reg.read s
  | .literal n, _ => n

inductive Arguments (Γ : List Kind) : List Kind → Type
  | nil : Arguments Γ []
  | cons (arg : Operand Γ t) (tail : Arguments Γ ts) : Arguments Γ (t :: ts)

def Arguments.read : Arguments Γ ts → Values Γ → Values ts
  | .nil, _ => .nil
  | .cons r rs, state => .cons (r.read state) (rs.read state)

inductive Binary where | add | sub | mul | div
  deriving Repr

inductive Operation : List Kind → Kind → Type
  | subWord : Operation [.word, .word] .word
  | fromBits (p) : Operation [.word] (.fp p)
  | bits (p) : Operation [.fp p] .word
  | ofWord (p) : Operation [.word] (.fp p)
  | convert (p q) : Operation [.fp p] (.fp q)
  | neg (p) : Operation [.fp p] (.fp p)
  | binary (p) (op : Binary) : Operation [.fp p, .fp p] (.fp p)
  | fma (p) : Operation [.fp p, .fp p, .fp p] (.fp p)

def Operation.eval : Operation ts t → Values ts → Option t.Value
  | .subWord, .cons a (.cons b .nil) => some (Vive.Values.Bin.sub.eval a b)
  | .fromBits p, .cons n .nil =>
    if n.toNat < 2^p.width then some (BitVec.ofNat p.width n.toNat) else none
  | .bits _, .cons a .nil => some a.toNat.toUInt64
  | .ofWord p, .cons n .nil => some (IEEE.ofWord p n)
  | .convert p q, .cons a .nil => some (IEEE.convert p q a)
  | .neg p, .cons a .nil => some (IEEE.negate p a)
  | .binary p op, .cons a (.cons b .nil) => some <| match op with
    | .add => IEEE.add p a b | .sub => IEEE.sub p a b
    | .mul => IEEE.mul p a b | .div => IEEE.div p a b
  | .fma p, .cons a (.cons b (.cons c .nil)) => some (IEEE.fma p a b c)

inductive Code : List Kind → Kind → Type
  | result {Γ ret} (value : Register Γ ret) : Code Γ ret
  | guard {Γ ret} (cmp : Vive.Values.Cmp) (left right : Operand Γ .word)
      (rest : Code Γ ret) : Code Γ ret
  | bind {Γ ret ts out} (op : Operation ts out) (args : Arguments Γ ts)
      (rest : Code (out :: Γ) ret) : Code Γ ret

def Code.eval {Γ : List Kind} {t : Kind} : Code Γ t → Values Γ → Option t.Value
  | .result r, state => some (r.read state)
  | .guard cmp lhs rhs rest, state =>
    if cmp.eval (lhs.read state) (rhs.read state) then rest.eval state else none
  | .bind op args rest, state => do
    let next ← op.eval (args.read state)
    rest.eval (.cons next state)

private def Kind.raw : (t : Kind) → t.Value → UInt64
  | .word, n => n
  | .fp _, a => a.toNat.toUInt64

private def fromRaw : (t : Kind) → UInt64 → Option t.Value
  | .word, n => some n
  | .fp p, n => (Operation.fromBits p).eval (.cons n .nil)

def hostInputs : (Γ : List Kind) → List UInt64 → Option (Values Γ)
  | [], [] => some .nil
  | t :: ts, x :: xs => do return .cons (← fromRaw t x) (← hostInputs ts xs)
  | _, _ => none

structure Procedure where
  name : String
  inputs : List Kind
  ret : Kind
  body : Code inputs ret

def Procedure.run (proc : Procedure) (args : List UInt64) : Option UInt64 := do
  let value ← proc.body.eval (← hostInputs proc.inputs args)
  return proc.ret.raw value

end Vive.IEEE.Scalar
