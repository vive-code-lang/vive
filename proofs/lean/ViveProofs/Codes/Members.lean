-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Index
import ViveProofs.Text.Scan

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

theorem parse_iff : CodeGroup.parseMember line token n = .ok (key,value) ↔ Assigned token n key value := by
  unfold CodeGroup.parseMember Assigned
  rw [← Text.scan_contains token '=']
  by_cases plain : Vive.Text.scan token (· != '=') = token.utf8ByteSize
  · simp [plain,pure,Except.pure,eq_comm]
  · have marked : token.contains '=' := by rw [← Text.scan_contains,bne_iff_ne]; exact plain
    let stop := Vive.Text.scan token (· != '=')
    let name := token.extract 0 ⟨stop⟩
    let raw := token.extract ⟨stop+1⟩ token.endPos
    have parts (lit : String) : token.splitOn "=" = [key,lit] ↔ name = key ∧ raw = lit ∧ ¬ lit.contains '=' :=
      Text.scan_pair token '=' marked
    simp only [beq_iff_eq,bne_iff_ne,ne_eq,plain,not_false_eq_true,
      ↓reduceIte,pure_bind,parts,← constant_iff]
    by_cases multiple : raw.contains '='
    · simp_all [raw,stop,invalidCodeRow,Vive.Surface.failAt,bind,Except.bind]
    · cases read : integerConstant? raw with
      | none => simp_all [name,raw,stop,invalidCodeRow,Vive.Surface.failAt]
      | some val => cases val <;> simp_all [name,raw,stop,invalidCodeRow,Vive.Surface.failAt,pure,Except.pure,and_assoc] <;> omega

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
