-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Emission.Form
import ViveProofs.Parser.Layout.Emission.Inline
import ViveProofs.Parser.Priority

/-! The braced spelling of each line form. Recovery handlers precede
    the protected statement, and an inline transfer follows its
    condition inside a block. Numeric updates keep the authored
    destination, operator and operand together. -/
namespace ViveProofs.Parser.Layout.Emission
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout (Emission Ending emitStatement emit inlineStatement?)
open Vive.Surface.Frame.Logical.Layout.Line

def recoveryTokens (ts : Array Token) (i : Nat) :=
  let site := ts[i]!.toSite
  [site.token "{",site.token "on",site.token "fail"] ++ (ts.extract (i+1) ts.size).toList ++
    [site.token ";"] ++ (ts.extract 0 i).toList ++ [site.token ";",site.token "}"]

def transferTokens (ts : Array Token) (i : Nat) :=
  let site := ts[0]!.toSite
  (ts.extract 0 i).toList ++ [site.token "{"] ++ (ts.extract i ts.size).toList ++ [site.token ";",site.token "}"]

def operatorSeparator (ts : Array Token) :=
  ts[1]!.text = "," ∧ ts[1]!.line = ts[2]!.line ∧ ts[1]!.column = ts[2]!.column

instance : Decidable (operatorSeparator ts) := by unfold operatorSeparator; infer_instance

def updates := (precedences.filter (fun row => 5 ≤ row.2)).map Prod.fst

theorem updates_iff (word : String) : word ∈ updates ↔ 5 ≤ priority word := by
  constructor
  · exact (show ∀ w ∈ updates, 5 ≤ priority w by decide +kernel) word
  · intro high
    have member := priority_mem (name:=word) (by omega)
    exact (show ∀ p ∈ precedences, 5 ≤ p.2 → p.1 ∈ updates by decide +kernel) (word,priority word) member high

def Compound (ts : Array Token) (i := 1) := i+2 ≤ ts.size ∧ ts[i+1]!.text = "=" ∧ ts[i]!.text ∈ updates

instance : Decidable (Compound ts i) := by unfold Compound; infer_instance

def ordinary (ts : Array Token) :=
  if Compound ts 2 ∧ operatorSeparator ts then ts[0]! :: (ts.extract 2 ts.size).toList else ts.toList

theorem updated (ts : Array Token) : (tableUpdate ts).toList = ordinary ts := by
  unfold tableUpdate ordinary operatorSeparator Compound Frame.Logical.Layout.insertedBefore
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,numeric_iff,updates_iff,Nat.reduceAdd,
    and_assoc,and_left_comm,and_comm]
  split <;> simp

def Tokens (ts : Array Token) (form : Form) (out : Array Token) :=
  match form with
  | .handler i => out.toList = recoveryTokens ts i
  | .assignment i => Conditional.Arms (ts.extract (i+1) ts.size) (ts.extract 0 (i+1)) out
  | .transfer i => out.toList = transferTokens ts i
  | .plain _ => out.toList = ordinary ts

def endOf (ts : Array Token) : Form → Ending
  | .plain true => if ts[0]!.text = "using" ∧ ¬ StoredHeader ts then .binding ts[0]! else .block ts[0]!
  | .plain false => if ts.back!.text = ":" then .complete else .semi ts[0]!.toSite
  | _ => .complete

def Output (ts : Array Token) (f : Form) (e : Emission) := Tokens ts f e.tokens ∧ e.ending = endOf ts f

private theorem immediate (tokens : Array Token) (last : Ending) :
    Except.ok (ε:=String) (Emission.mk tokens last) = .ok e ↔ e.tokens.toList = tokens.toList ∧ e.ending = last := by
  cases e
  simp [eq_comm]

private theorem awaited (r : Except String (Array Token)) :
    (do let tokens ← r; pure (Emission.mk tokens .complete)) = .ok e ↔ r = .ok e.tokens ∧ e.ending = .complete := by
  cases r <;> cases e <;> simp [bind,Except.bind,pure,Except.pure,eq_comm]

theorem spell_iff : spell path ts form = .ok e ↔ Output ts form e := by
  cases form with
  | handler i => rw [spell,immediate]; simp [Output,Tokens,endOf,handler,recoveryTokens]
  | assignment i => rw [spell,awaited,Conditional.arms_iff]; rfl
  | transfer i => rw [spell,immediate]; simp [Output,Tokens,endOf,exit,transferTokens]
  | plain open_ =>
    rw [spell,immediate,updated]
    cases open_ <;> simp [Output,Tokens,endOf,ending,Bool.eq_false_iff,storedHeader_iff]

def Simple (ts : Array Token) (deep : Bool) (e : Emission) :=
  ∃ form, Classified ts deep form ∧ Output ts form e

private theorem read_iff : read path ts deep = .ok e ↔ Simple ts deep e := by
  simp only [Frame.Logical.Layout.Line.read,Simple,←classify_iff,exists_eq_left',spell_iff]

def Statement (ts : Array Token) (deep : Bool) (e : Emission) :=
  ((∀ i, ¬Child ts deep i) ∧ Simple ts deep e) ∨
    ∃ i child, Child ts deep i ∧ Simple (ts.extract (i+1) ts.size) false child ∧ Enclosed ts i child e

theorem statement_iff : emitStatement path ts deep = .ok e ↔ Statement ts deep e := by
  unfold emitStatement Statement
  simp only [←child_iff,←read_iff (path:=path),←enclose_iff (path:=path)]
  cases inlineStatement? ts deep with
  | none => simp
  | some i =>
    cases h : read path (ts.extract (i+1) ts.size) false <;> simp [h,bind,Except.bind]

def Arm (ts : Array Token) (i : Nat) (e : Emission) :=
  if i+1 < ts.size then
    ∃ child, Statement (ts.extract (i+1) ts.size) false child ∧ Enclosed ts i child e
  else e.tokens.toList = pattern ts i ∧ e.ending = .block ts[0]!

def Emitted (ts : Array Token) (deep : Bool) (e : Emission) :=
  ((∀ i, ¬Arrow ts i) ∧ Statement ts deep e) ∨ ∃ i, Arrow ts i ∧ Arm ts i e

theorem emit_iff : emit path ts deep = .ok e ↔ Emitted ts deep e := by
  unfold emit Emitted
  simp only [←arrow_iff,←statement_iff (path:=path)]
  cases arrow ts with
  | none => simp
  | some i =>
    simp only [Option.some.injEq,exists_eq_left',Arm,←statement_iff (path:=path),←enclose_iff (path:=path)]
    split
    · cases h : emitStatement path (ts.extract (i+1) ts.size) false <;> simp [h,bind,Except.bind]
    · rw [immediate,caseHead_eq]; simp

theorem Emitted.unique (a : Emitted ts deep e) (b : Emitted ts deep f) : e = f :=
  Except.ok.inj (((emit_iff (path:="")).mpr a).symm.trans (emit_iff.mpr b))

end ViveProofs.Parser.Layout.Emission
