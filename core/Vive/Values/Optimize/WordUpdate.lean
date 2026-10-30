import Vive.Values.IR.Program

namespace Vive.Values.WordUpdate

/-- An ordinary instruction adds the given delta modulo the word width. -/
inductive Matches : Op → Nat → UInt64 → Prop where
  | add (i n) : Matches (.bin .add i (.reg i) (.lit n)) i n
  | addLeft (i n) : Matches (.bin .add i (.lit n) (.reg i)) i n
  | sub (i n) : Matches (.bin .sub i (.reg i) (.lit n)) i (-n)

def At (p : CheckedProc) (pc i : Nat) (delta : UInt64) (yes no : Nat) : Prop :=
  ∃ op, p.code[pc]? = some (.step op yes no) ∧ Matches op i delta

structure Step (p : CheckedProc) (pc : Nat) where
  slot : Nat
  delta : UInt64
  yes : Nat
  no : Nat
  atPC : At p pc slot delta yes no

@[inline] def read? (p : CheckedProc) (pc : Nat) : Option (Step p pc) :=
  match hit : p.code[pc]? with
  | some (.step (.bin .add i (.reg j) (.lit n)) yes no) =>
    if same : i = j then some ⟨i,n,yes,no,_,hit,by subst j; exact .add i n⟩ else none
  | some (.step (.bin .add i (.lit n) (.reg j)) yes no) =>
    if same : i = j then some ⟨i,n,yes,no,_,hit,by subst j; exact .addLeft i n⟩ else none
  | some (.step (.bin .sub i (.reg j) (.lit n)) yes no) =>
    if same : i = j then some ⟨i,-n,yes,no,_,hit,by subst j; exact .sub i n⟩ else none
  | _ => none

end Vive.Values.WordUpdate
