-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Emission.Selectors

/-! A constant byte match has a nonempty list of quoted keys
    separated by bars. The result is one independent branch for
    every key, in source order and located at that key. -/
namespace ViveProofs.Parser.Layout.Emission
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout.Line (byteKeys byteChoices alternatives)

def Quoted (t : Token) := Vive.Core.ByteLiterals.quoted t.text

inductive Keys : List Token → List Token → Prop
  | last (key : Quoted k) : Keys [k] [k]
  | more (key : Quoted k) (bar : sep.text = "|") (rest : Keys xs ys) : Keys (k :: sep :: xs) (k :: ys)

theorem Keys.length (h : Keys xs keys) : xs.length + 1 = keys.length * 2 := by
  induction h with
  | last => rfl
  | more _ _ _ ih => simp only [List.length_cons]; omega

theorem Keys.sublist (h : Keys xs keys) : keys.Sublist xs := by
  induction h with
  | last => exact .refl _
  | more _ _ _ ih => exact (ih.cons _).cons₂ _

private theorem scanned (xs : List Token) (seen : List Token) :
    byteKeys seen xs = some result → ∃ keys, Keys xs keys ∧ result = seen.reverse ++ keys := by
  cases xs with
  | nil => simp [byteKeys]
  | cons k rest =>
    cases rest with
    | nil =>
      rw [byteKeys]
      split
      · rename_i q
        intro eq
        cases Option.some.inj eq
        exact ⟨_,.last q,by simp⟩
      · intro h; cases h
    | cons bar tail =>
      rw [byteKeys]
      split
      · rename_i both
        simp only [Bool.and_eq_true] at both
        obtain ⟨q,b⟩ := both
        intro eq
        obtain ⟨_,more,done⟩ := scanned tail (k::seen) eq
        exact ⟨_,.more q (beq_iff_eq.mp b) more,by simpa using done⟩
      · intro h; cases h

private theorem Keys.scans (h : Keys xs keys) (seen : List Token) :
    byteKeys seen xs = some (seen.reverse ++ keys) := by
  induction h generalizing seen with
  | last key => unfold Quoted at key; simp [byteKeys,key]
  | more q b _ ih => unfold Quoted at q; simp [byteKeys,q,b,ih]

theorem keys_iff : byteKeys [] xs = some keys ↔ Keys xs keys := by
  constructor
  · intro h
    obtain ⟨_,found,rfl⟩ := scanned xs [] h
    exact found
  · intro h
    exact h.scans []

def ByteMatch (ts : Array Token) (i : Nat) (keys : List Token) :=
  Quoted ts[0]! ∧ i > 1 ∧ ts.size = i+2 ∧ ts.back!.text.front.isDigit ∧
    Keys (ts.extract 0 i).toList keys

theorem bytes_iff : byteChoices ts i = some keys ↔ ByteMatch ts i keys := by
  unfold byteChoices ByteMatch Quoted
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc]
  split
  · rename_i yes; simp [yes.1,yes.2.1,yes.2.2.1,yes.2.2.2,keys_iff]
  · rename_i no
    constructor
    · intro bad; cases bad
    · rintro ⟨a,b,c,d,_⟩; exact (no ⟨a,b,c,d⟩).elim

theorem ByteMatch.width (h : ByteMatch ts i keys) : i+1 = keys.length*2 := by
  obtain ⟨_,_,eq,_,k⟩ := h
  have len := k.length
  simp only [Array.length_toList,Array.size_extract,Nat.sub_zero] at len
  omega

def choice (arrow result key : Token) :=
  let at_ := key.toSite
  [at_.token "case",key,arrow,at_.token "{",at_.token "return",result,at_.token ";",at_.token "}"]

def keyCases (ts : Array Token) (i : Nat) (keys : List Token) := keys.flatMap (choice ts[i]! ts.back!)

private theorem gathered (arrow result : Token) (keys : List Token) (acc : Array Token) :
    (keys.foldl (fun xs key => xs ++ (choice arrow result key).toArray) acc).toList =
      acc.toList ++ keys.flatMap (choice arrow result) := by
  induction keys generalizing acc with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem alternatives_eq : (alternatives ts i keys).toList = keyCases ts i keys := gathered _ _ _ #[]

theorem ByteMatch.sites (h : ByteMatch ts i keys) (src : Sites p ts.toList) : Sites p (keyCases ts i keys) := by
  have size := h.2.2.1
  have arrow := src.item (i:=i) (by omega)
  have final := src.last (by omega)
  intro t mem
  obtain ⟨key,hit,member⟩ := List.mem_flatMap.mp mem
  have site := src.extract 0 i key (h.2.2.2.2.sublist.subset hit)
  have all : Sites p (choice ts[i]! ts.back! key) := by simp [choice,site,arrow,final]
  exact all t member

end ViveProofs.Parser.Layout.Emission
