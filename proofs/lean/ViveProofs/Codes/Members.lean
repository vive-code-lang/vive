-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Index
import ViveProofs.Text.Scan

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

theorem parse_iff : CodeGroup.parseMember line token n = .ok (key,value) ↔ Assigned token n key value := by
  unfold CodeGroup.parseMember Assigned
  cases read : Vive.Text.splitFirst? token '=' with
  | none =>
    have bare := mt (Text.contains_iff ..).mp ((Text.first_none ..).mp read)
    simp [bare,pure,Except.pure,eq_comm]
  | some field =>
    obtain ⟨k,raw⟩ := field
    have hit : token.contains '=' := (Text.contains_iff ..).mpr (by rw [(Text.first_some _).mp read |>.1]; simp)
    have pair (lit : String) : token.splitOn "=" = [key,lit] ↔ k = key ∧ raw = lit ∧ ¬lit.contains '=' := by
      rw [show "=" = String.singleton '=' from rfl,Text.first_pair,read,Option.some.injEq,Prod.mk.injEq,and_assoc]
    simp only [hit,↓reduceIte,pair,←constant_iff]
    by_cases repeat_ : raw.contains '='
    · simp_all [invalidCodeRow,Vive.Surface.failAt,bind,Except.bind]
    · cases got : integerConstant? raw with
      | none => simp_all [invalidCodeRow,Vive.Surface.failAt]
      | some v => cases v <;> simp_all [invalidCodeRow,Vive.Surface.failAt,bind,Except.bind,pure,Except.pure,and_assoc] <;> omega

structure Model (b : CodeGroup.Builder) (xs : List Entry) (n : Nat) : Prop where
  index : Indexed b.byName xs
  seen : ∀ i, i ∈ b.seen ↔ i ∈ xs.map Prod.snd
  list : b.members.toList = xs
  next : b.next = n

theorem Model.start (lines : Array Vive.Source.Line) (columns : Bool) : Model (.start lines columns) [] 0 := by
  unfold CodeGroup.Builder.start
  exact ⟨⟨Indexed.empty.legal,by simp⟩,by simp,rfl,rfl⟩

def insert (b : CodeGroup.Builder) (k : String) (i : Nat) : CodeGroup.Builder :=
  ⟨b.byName.insert k i,b.members.push (k,i),b.seen.insert i,i+1⟩

theorem Model.insert (h : Model b xs n) (fresh : Fresh xs k i) :
    Model (insert b k i) (xs ++ [(k,i)]) (i+1) := by
  refine ⟨h.index.insert fresh,?_,by simp [Codes.insert,h.list],rfl⟩
  intro j
  simp [Codes.insert,h.seen,or_comm]
  rw [eq_comm (a := i)]

private theorem adds_of_read (h : Model b xs n) (read : CodeGroup.parseMember line tok b.next = .ok (k,i)) :
    b.add family line tok = .ok out ↔ Fresh xs k i ∧ out = insert b k i := by
  unfold Fresh
  rw [← Grammar.Lexical.name_iff, ← h.index.member, ← h.seen, Std.HashMap.mem_iff_contains,
    Std.HashSet.mem_iff_contains]
  simp only [CodeGroup.Builder.add,read,bind,Except.bind,pure,Except.pure,invalidCodeRow,Vive.Surface.failAt,
    Std.HashMap.containsThenInsert_fst,Std.HashMap.containsThenInsert_snd,
    Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd]
  repeat' split <;> simp_all [insert]
  · omega
  · exact eq_comm

theorem adds_iff (h : Model b xs n) : b.add family line tok = .ok out ↔
    ∃ k i, Assigned tok n k i ∧ Fresh xs k i ∧ out = insert b k i := by
  constructor
  · intro ok
    obtain ⟨⟨k,i⟩,read,_⟩ := bind_ok ok
    exact ⟨k,i,h.next ▸ parse_iff.mp read, (adds_of_read h read).mp ok⟩
  · rintro ⟨k,i,assign,rest⟩
    exact (adds_of_read h (parse_iff.mpr (h.next.symm ▸ assign))).mpr rest

end ViveProofs.Codes
