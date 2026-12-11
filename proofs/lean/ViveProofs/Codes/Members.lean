-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Index

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

theorem parse_iff : CodeGroup.parseMember line token n = .ok (key,value) ↔ Assigned token n key value := by
  unfold CodeGroup.parseMember Assigned
  simp only [← constant_iff]
  by_cases explicit : token.contains '='
  · simp only [explicit,↓reduceIte,pure_bind]
    split
    · rename_i k l form
      cases read : integerConstant? l with
      | error e => simp [form,read,Except.mapError, bind, Except.bind]
      | ok v =>
        cases v with
        | none => simp [form,read,Except.mapError,bind,Except.bind,Vive.Source.Line.problem]
        | some val =>
          cases val <;> simp [form,read,Except.mapError,bind,Except.bind,Vive.Source.Line.problem,pure,Except.pure,and_assoc]; omega
    · rename_i invalid
      simp only [Vive.Source.Line.problem]
      constructor
      · intro bad; contradiction
      · rintro ⟨lit,eq,_⟩
        exact (invalid _ _ eq).elim
  · simp [explicit, pure, Except.pure,eq_comm]

structure Model (b : CodeGroup.Builder) (xs : List Entry) (n : Nat) : Prop where
  index : Indexed b.byName xs
  seen : ∀ i, i ∈ b.seen ↔ i ∈ xs.map Prod.snd
  list : b.members.toList = xs
  next : b.next = n

theorem Model.start : Model {} [] 0 := ⟨Indexed.empty,by simp,rfl,rfl⟩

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
  simp only [CodeGroup.Builder.add,read]
  simp only [bind,Except.bind]
  by_cases name : Vive.Identifier.valid k
  · by_cases keyPresent : b.byName.contains k
    · simp [name,keyPresent, Vive.Source.Line.problem, pure, Except.pure]
    · by_cases large : i ≥ 2^64
      · simp [name,keyPresent,large, Nat.not_lt.mpr large,Vive.Source.Line.problem,pure,Except.pure]
      · cases b.seen.contains i <;>
          simp [name,keyPresent,large,Nat.lt_of_not_ge large,Vive.Source.Line.problem,pure,Except.pure,insert,eq_comm]
  · simp [name,Vive.Source.Line.problem]

theorem adds_iff (h : Model b xs n) : b.add family line tok = .ok out ↔
    ∃ k i, Assigned tok n k i ∧ Fresh xs k i ∧ out = insert b k i := by
  constructor
  · intro ok
    obtain ⟨⟨k,i⟩,read,_⟩ := bind_ok ok
    exact ⟨k,i,h.next ▸ parse_iff.mp read, (adds_of_read h read).mp ok⟩
  · rintro ⟨k,i,assign,rest⟩
    exact (adds_of_read h (parse_iff.mpr (h.next.symm ▸ assign))).mpr rest

end ViveProofs.Codes
