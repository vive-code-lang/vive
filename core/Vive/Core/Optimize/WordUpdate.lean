import Vive.Core.IR.Program

namespace Vive.Core.WordUpdate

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

@[inline] def Step.at? (s : Step p pc) (i : Nat) (n : UInt64) : Option (PLift (At p pc i n s.yes s.no)) :=
  if h : s.slot = i ∧ s.delta = n then some ⟨h.1 ▸ h.2 ▸ s.atPC⟩ else none

/-- The second update starts at the first one's success edge by default.
    A caller following a jump supplies and connects the actual entry. -/
inductive Pair (p : CheckedProc) (first second stop i j : Nat) (x y : UInt64) (entry : Nat := second) : Prop where
  | forward (a : At p first i x second no₁) (b : At p entry j y stop no₂)
  | reverse (a : At p first j y second no₁) (b : At p entry i x stop no₂)

def Step.pair? (a : Step p first) (b : Step p entry) (i j : Nat) (x y : UInt64) :
    Option (PLift (Pair p first a.yes b.yes i j x y entry)) :=
  (do return ⟨.forward (← a.at? i x).down (← b.at? j y).down⟩) <|>
  (do return ⟨.reverse (← a.at? j y).down (← b.at? i x).down⟩)

end Vive.Core.WordUpdate
