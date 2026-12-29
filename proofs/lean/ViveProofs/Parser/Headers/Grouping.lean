-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Start

/-! Each direct signature token is retained, with a comma only at a
    spaced, top-level boundary between groups. -/
namespace ViveProofs.Parser.Headers.Direct
open Vive.Surface (Token)
open Vive.Surface.Frame.Logical.Direct (consume separator completes scan)
abbrev Context := Vive.Surface.Frame.Logical.Direct.Group

def Boundary (st : Context) (prior t next : Token) :=
  st.nesting = st.level ∧ (prior.line < t.line ∨ prior.endColumn < t.column) ∧ prior.text ∉ [":","=","&","@",".","|","-"] ∧
    ((st.closed ∧ (Grammar.Lexical.Name t.unquoted.text (!st.inputs) ∨ t.text = "..")) ∨
      (st.kind == .bare ∧ st.names ∧ (t.text ∈ ["edit","val","take","..","&"] ∨
        (Grammar.Lexical.Name t.unquoted.text (!st.inputs) ∧ ¬st.afterModifier ∧ next.text ∈ ["(", "[", "."]))))

theorem separator_iff : separator st prior t next ↔ Boundary st prior t next := by
  simp only [separator,Vive.Surface.Frame.Logical.Direct.startsGroup,Bool.false_and,Bool.or_false,
    Boundary,← Grammar.Lexical.name_iff,← and_assoc,← Bool.and_eq_true]
  cases (st.kind == .bare && st.names) <;> cases st.closed <;> cases st.afterModifier <;>
    cases Vive.Identifier.valid t.unquoted.text (!st.inputs) <;>
    simp [Vive.Surface.Frame.Logical.startsSelector,Vive.Surface.Frame.Logical.Direct.mode,and_assoc,or_assoc,or_comm,or_left_comm]

def End (st : Context) (ts : Array Token) (i : Nat) (t : Token) :=
  st.nesting = 0 ∧ (t.text ∈ ["<body>","=>"] ∨ (st.inputs ∧ t.text ∈ ["->","!"]) ∨
    (t.text = "ok" ∧ ¬st.inputs ∧ word ts (i+1) = some "("))

theorem completes_iff : completes st ts i t.text ↔ End st ts i t := by
  simp [completes,End,Vive.Surface.Frame.Logical.bodyMarkers,word_test,and_assoc,or_assoc]

inductive Grouping (ts : Array Token) : Nat → Context → List Token → Nat → Prop
  | end_ (last : ts.size ≤ i+1) : Grouping ts i st [] i
  | clause (here : i+1 < ts.size) (end_ : End st ts i ts[i]) : Grouping ts i st [] i
  | next (here : i+1 < ts.size) (more : ¬End st ts i ts[i]) (same : ¬Boundary st ts[i-1] ts[i] ts[i+1])
      (tail : Grouping ts (i+1) (consume st ts[i-1] ts[i]) xs j) :
      Grouping ts i st (ts[i] :: xs) j
  | comma (here : i+1 < ts.size) (more : ¬End st ts i ts[i]) (split_ : Boundary st ts[i-1] ts[i] ts[i+1])
      (tail : Grouping ts (i+1) (consume st.restart ts[i-1] ts[i]) xs j) :
      Grouping ts i st ((ts[i].toSite.token ",") :: ts[i] :: xs) j

theorem grouping (ts : Array Token) (i : Nat) (st : Context) : ∃ xs j, Grouping ts i st xs j := by
  by_cases last : ts.size ≤ i+1
  · exact ⟨[],i,.end_ last⟩
  have here : i+1 < ts.size := by omega
  by_cases stop : End st ts i ts[i]
  · exact ⟨[],i,.clause here stop⟩
  by_cases boundary : Boundary st ts[i-1] ts[i] ts[i+1]
  · obtain ⟨_,_,tail⟩ := grouping ts (i+1) (consume st.restart ts[i-1] ts[i])
    exact ⟨_,_,.comma here stop boundary tail⟩
  · obtain ⟨_,_,tail⟩ := grouping ts (i+1) (consume st ts[i-1] ts[i])
    exact ⟨_,_,.next here stop boundary tail⟩
termination_by ts.size - i

theorem Grouping.result (h : Grouping ts i st xs j) (acc : Array Token) :
    scan ts i st (some acc) = (some (acc ++ xs.toArray),j) := by
  induction h generalizing acc with
  | end_ last => rw [scan,dif_neg (by omega)]; simp
  | clause here stop => rw [scan,dif_pos here]; simp [completes_iff,stop]
  | next here more no tail ih | comma here more no tail ih =>
    rw [scan,dif_pos here]
    simp only [completes_iff,more,separator_iff,no,↓reduceIte,Option.map,Option.getD_some,ih,Prod.mk.injEq,Option.some.injEq,and_true]
    apply Array.toList_inj.mp
    simp

/-- With no written prefix, unchanged tokens stay in the input until a comma. -/
theorem Grouping.original (h : Grouping ts i st xs j) :
    let (out,k) := scan ts i st none
    (out.elim ts (· ++ ts.extract k ts.size)).toList = ts.toList.take i ++ xs ++ ts.toList.drop j := by
  induction h with
  | end_ last => rw [scan,dif_neg (by omega)]; simp
  | clause here stop => rw [scan,dif_pos here]; simp [completes_iff,stop]
  | next here more no _ ih =>
    rw [scan,dif_pos here]
    simp only [completes_iff,more,separator_iff,no,↓reduceIte,Option.map,ih]
    rw [List.take_succ_eq_append_getElem (by simp; omega)]
    simp
  | comma here more yes tail _ =>
    rw [scan,dif_pos here]
    simp [completes_iff,more,separator_iff,yes,Option.map,tail.result]
    exact List.take_of_length_le (by simp)

theorem Grouping.forward (h : Grouping ts i st xs j) : i ≤ j := by induction h <;> omega
theorem Grouping.bound (h : Grouping ts i st xs j) (inside : i < ts.size) : j < ts.size := by induction h <;> omega

theorem Grouping.unique (a : Grouping ts i st xs j) (b : Grouping ts i st ys k) : xs = ys ∧ j = k := by
  simpa using (a.result #[]).symm.trans (b.result #[])

end ViveProofs.Parser.Headers.Direct
