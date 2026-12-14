-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Grouping
import ViveProofs.Parser.Headers.Insertion

/-! Exact normalized token sequence for direct signatures. All source
    tokens occur in order, including their sites, and the final marker
    survives. A truncated name leaves the original tokens untouched. -/
namespace ViveProofs.Parser.Headers.Direct
open Vive.Surface (Token)
open Vive.Surface.Frame.Logical (argumentStart signaturePlaces)
open Vive.Surface.Frame.Logical.Direct (initial)

def Completed (ts : Array Token) (i : Nat) (rest : List Token) : Prop :=
  ∃ xs j, Grouping ts i (initial ts i) xs j ∧ rest = xs ++ ts.toList.drop j

private theorem completion (ts : Array Token) (i : Nat) : ∃ rest, Completed ts i rest := by
  obtain ⟨xs,j,h⟩ := grouping ts i (initial ts i)
  exact ⟨_,xs,j,h,rfl⟩

private theorem Completed.result (h : Completed ts i rest) (acc : Option (Array Token)) :
    (Vive.Surface.Frame.Logical.Direct.finish ts i acc).toList = (acc.getD (ts.extract 0 i)).toList ++ rest := by
  obtain ⟨xs,j,groups,rfl⟩ := h
  cases acc with
  | none => simpa [Vive.Surface.Frame.Logical.Direct.finish] using groups.original
  | some acc =>
    simp [Vive.Surface.Frame.Logical.Direct.finish,groups.result]
    exact List.take_of_length_le (by simp)

def form (ts : Array Token) (i : Nat) (first : Token) (xs : List Token) (j : Nat) (rest : List Token) :=
  ts.toList.take i ++ (first.toSite.token "(" :: (xs ++ (ts[j]!.toSite.token ")" :: rest)))

def ready (t : Token) := t.text ∈ ["(",":","<eof>"]

inductive Normal (ts : Array Token) : List Token → Prop
  | missing (at_ : Start ts i) (none_ : ts[i]? = none) : Normal ts ts.toList
  | given (at_ : Start ts i) (head : ts[i]? = some t) (done : ready t)
      (end_ : Completed ts i rest) : Normal ts (ts.toList.take i ++ rest)
  | inserted (at_ : Start ts i) (head : ts[i]? = some t) (implicit_ : ¬ready t)
      (groups : Grouping ts i {} xs j) (end_ : Completed ts j rest) : Normal ts (form ts i t xs j rest)

private theorem ready_iff : ["(",":","<eof>"].contains t.text ↔ ready t := by simp [ready]

private theorem result (h : Normal ts xs) : (signaturePlaces ts).toList = xs := by
  unfold signaturePlaces
  cases h with
  | missing at_ no => simp only [start_iff.mpr at_,no]
  | given at_ head done finish =>
    simp only [start_iff.mpr at_,head,ready_iff,done,↓reduceIte,finish.result]
    simp
  | inserted at_ head no groups finish =>
    simp only [start_iff.mpr at_,head,ready_iff,no,↓reduceIte,groups.result,finish.result]
    simp [form]

theorem normalized (ts : Array Token) : Normal ts (signaturePlaces ts).toList := by
  have at_ := start_iff.mp (show argumentStart ts = _ from rfl)
  cases head : ts[argumentStart ts]? with
  | none =>
    have h := Normal.missing at_ head
    rw [result h]
    exact h
  | some t =>
    by_cases done : ready t
    · obtain ⟨_,finish⟩ := completion ts (argumentStart ts)
      have h := Normal.given at_ head done finish
      rw [result h]
      exact h
    · obtain ⟨_,j,groups⟩ := grouping ts (argumentStart ts) {}
      obtain ⟨_,finish⟩ := completion ts j
      have h := Normal.inserted at_ head done groups finish
      rw [result h]
      exact h

theorem normalize_iff : signaturePlaces ts = out ↔ Normal ts out.toList :=
  ⟨fun e => e ▸ normalized ts,fun h => Array.toList_inj.mp (result h)⟩

theorem truncated (ts : Array Token) (h : ts.size ≤ 2) : signaturePlaces ts = ts := by
  have ge := at_least_two ts
  exact normalize_iff.mpr (.missing (start_iff.mp rfl) (Array.getElem?_eq_none (by omega)))

private theorem drop (ts : Array Token) (i : Nat) (ok : i < ts.size) : ts.toList.drop i = ts[i] :: ts.toList.drop (i+1) :=
  List.drop_eq_getElem_cons (by simpa)

theorem Grouping.insertion (h : Grouping ts i st xs j) (finish : Insertion (ts.toList.drop j) rest) :
    Insertion (ts.toList.drop i) (xs ++ rest) := by
  induction h with
  | end_ | clause => exact finish
  | next here _ _ _ ih =>
    rw [drop ts _ (by omega)]
    exact .keep (ih finish)
  | comma here _ _ _ ih =>
    rw [drop ts _ (by omega)]
    exact .supply (.inr (.inl rfl)) (.keep (ih finish))

theorem Completed.insertion (h : Completed ts i rest) : Insertion (ts.toList.drop i) rest := by
  obtain ⟨_,_,groups,rfl⟩ := h
  exact groups.insertion (.same _)

private theorem addAt {ts : Array Token} (ok : i < ts.size) (word : Punctuation w) (body : Insertion (ts.toList.drop i) xs) :
    Insertion (ts.toList.drop i) (ts[i]!.toSite.token w :: xs) := by
  rw [drop ts i ok] at body ⊢
  rw [getElem!_pos ts i ok]
  exact .supply word body

theorem Normal.insertion (h : Normal ts xs) : Insertion ts.toList xs := by
  cases h with
  | missing => exact .same _
  | @given i _ _ _ _ _ finish =>
    simpa using finish.insertion.prior (ts.toList.take i)
  | @inserted i t body j rest _ head _ groups finish =>
    obtain ⟨ok,rfl⟩ := Array.getElem?_eq_some_iff.mp head
    have close := addAt (groups.bound ok) (.inr (.inr rfl)) finish.insertion
    have wrap := addAt ok (.inl rfl) (groups.insertion close)
    simpa [form,getElem!_pos ts i ok] using wrap.prior (ts.toList.take i)

theorem keeps_source (ts : Array Token) : ts.toList.Sublist (signaturePlaces ts).toList :=
  (normalized ts).insertion.sublist

theorem keeps_last (ts : Array Token) : (signaturePlaces ts).back? = ts.back? := by
  simpa [Array.back?_eq_getElem?,List.getLast?_eq_getElem?] using (normalized ts).insertion.last

theorem keeps_markers (ts : Array Token) :
    (signaturePlaces ts).toList.filter (·.text == "<eof>") = ts.toList.filter (·.text == "<eof>") :=
  (normalized ts).insertion.sentinels

end ViveProofs.Parser.Headers.Direct
