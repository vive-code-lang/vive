-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Grouping
import ViveProofs.Parser.Headers.Insertion

/-! Exact normalized token sequence for direct signatures. All source
    tokens occur in order, including their sites, and the final marker
    survives. A truncated name leaves the original tokens untouched. -/
namespace ViveProofs.Parser.Headers.Direct
open Vive.Surface (Token)
open Vive.Surface.Frame.Logical (argumentStart signaturePlaces)

def tail (ts : Array Token) (j : Nat) := (ts[j]!.toSite.token ")") :: ts.toList.drop j

def form (ts : Array Token) (i : Nat) (first : Token) (xs : List Token) (j : Nat) :=
  ts.toList.take i ++ (first.toSite.token "(" :: (xs ++ tail ts j))

def ready (t : Token) := t.text ∈ ["(",":","<eof>"]

inductive Normal (ts : Array Token) : List Token → Prop
  | missing (at_ : Start ts i) (none_ : ts[i]? = none) : Normal ts ts.toList
  | given (at_ : Start ts i) (head : ts[i]? = some t) (done : ready t) : Normal ts ts.toList
  | inserted (at_ : Start ts i) (head : ts[i]? = some t) (implicit_ : ¬ready t)
      (groups : Grouping ts i {} xs j) : Normal ts (form ts i t xs j)

private theorem ready_iff : ["(",":","<eof>"].contains t.text ↔ ready t := by simp [ready]

private theorem result (h : Normal ts xs) : (signaturePlaces ts).toList = xs := by
  unfold signaturePlaces
  cases h with
  | missing at_ no => simp only [start_iff.mpr at_,no]
  | given at_ head done => simp only [start_iff.mpr at_,head,ready_iff,done,↓reduceIte]
  | inserted at_ head no groups =>
    simp only [start_iff.mpr at_,head,ready_iff,no,↓reduceIte,groups.result]
    simp [form,tail]
    exact List.take_of_length_le (by simp)

theorem normalized (ts : Array Token) : Normal ts (signaturePlaces ts).toList := by
  have at_ := start_iff.mp (show argumentStart ts = _ from rfl)
  cases head : ts[argumentStart ts]? with
  | none =>
    have h := Normal.missing at_ head
    rw [result h]
    exact h
  | some t =>
    by_cases done : ready t
    · have h := Normal.given at_ head done
      rw [result h]
      exact h
    · obtain ⟨_,_,groups⟩ := grouping ts (argumentStart ts) {}
      have h := Normal.inserted at_ head done groups
      rw [result h]
      exact h

theorem normalize_iff : signaturePlaces ts = out ↔ Normal ts out.toList :=
  ⟨fun e => e ▸ normalized ts,fun h => Array.toList_inj.mp (result h)⟩

theorem truncated (ts : Array Token) (h : ts.size ≤ 2) : signaturePlaces ts = ts := by
  have ge := at_least_two ts
  exact normalize_iff.mpr (.missing (start_iff.mp rfl) (Array.getElem?_eq_none (by omega)))

private theorem drop (ts : Array Token) (i : Nat) (ok : i < ts.size) : ts.toList.drop i = ts[i] :: ts.toList.drop (i+1) :=
  List.drop_eq_getElem_cons (by simpa)

private theorem end_tail (ok : i < ts.size) : Insertion (ts.toList.drop i) (tail ts i) := by
  rw [tail,drop ts i ok,getElem!_pos ts i ok]
  exact .supply (.inr (.inr rfl)) (.same _)

theorem Grouping.insertion (h : Grouping ts i st xs j) (ok : i < ts.size) :
    Insertion (ts.toList.drop i) (xs ++ tail ts j) := by
  induction h with
  | end_ | clause => exact end_tail ok
  | next here _ _ _ ih =>
    rw [drop ts _ ok]
    exact .keep (ih here)
  | comma here _ _ _ ih =>
    rw [drop ts _ ok]
    exact .supply (.inr (.inl rfl)) (.keep (ih here))

theorem Normal.insertion (h : Normal ts xs) : Insertion ts.toList xs := by
  cases h with
  | missing | given => exact .same _
  | @inserted i t body j _ head _ groups =>
    obtain ⟨ok,rfl⟩ := Array.getElem?_eq_some_iff.mp head
    have within := groups.insertion ok
    have wrap : Insertion (ts.toList.drop i) (ts[i].toSite.token "(" :: (body ++ tail ts j)) := by
      rw [drop ts i ok] at within ⊢
      exact .supply (.inl rfl) within
    simpa [form] using wrap.prior (ts.toList.take i)

theorem keeps_source (ts : Array Token) : ts.toList.Sublist (signaturePlaces ts).toList :=
  (normalized ts).insertion.sublist

theorem keeps_last (ts : Array Token) : (signaturePlaces ts).back? = ts.back? := by
  simpa [Array.back?_eq_getElem?,List.getLast?_eq_getElem?] using (normalized ts).insertion.last

theorem keeps_markers (ts : Array Token) :
    (signaturePlaces ts).toList.filter (·.text == "<eof>") = ts.toList.filter (·.text == "<eof>") :=
  (normalized ts).insertion.sentinels

end ViveProofs.Parser.Headers.Direct
