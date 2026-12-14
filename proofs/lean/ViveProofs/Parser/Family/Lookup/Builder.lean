-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Lookup
import ViveProofs.Grammar.ByteCells

/-! A fold through the selected source cells. Each added key decodes
    the literal at the given column, has positive length, is fresh
    among the preceding keys and carries the current member's tag. -/
namespace ViveProofs.Parser.Family
open Vive
open Vive.Surface.Frame (invalidCodeRow)
open Vive.Surface.Frame.CodeLookup
open Vive.Core.Result (bind_ok)
namespace Lookup
open Grammar.ByteCells (Literal)
open Vive.Surface.Frame.CodeColumns (readBytes)
open Vive.Surface.Frame (CodeGroup)
open Vive.Source (Line)

def Cell (j : Nat) (row : Line) (bs : Array UInt8) :=
  bs ≠ #[] ∧ ∃ raw, row.words[j+1]? = some raw ∧ Literal raw bs.toList

inductive Mapped (j : Nat) : List (String × Nat) → List Line → List Key → Prop
  | empty : Mapped j [] [] []
  | next (first : Cell j row bytes) (rest : Mapped j es rs ks) :
      Mapped j ((name,tag)::es) (row::rs) ((bytes,tag)::ks)

private structure Seen (b : Builder) : Prop where
  unique : (b.keys.toList.map Prod.fst).Nodup
  marked : ∀ x, x ∈ b.seen ↔ x ∈ b.keys.toList.map Prod.fst

private def push (b : Builder) (k : Key) : Builder := ⟨b.seen.insert k.1,b.keys.push k⟩

private theorem Seen.next (h : Seen b) (newKey : k.1 ∉ b.keys.toList.map Prod.fst) : Seen (push b k) := by
  constructor
  · simp only [push,Array.push_toList,List.map_append,List.map_singleton]
    refine List.pairwise_append.mpr ⟨h.unique,by simp,?_⟩
    intro a mem b single eq
    cases List.mem_singleton.mp single
    exact newKey (eq ▸ mem)
  · intro x
    simp only [push,Std.HashSet.mem_insert,beq_iff_eq,h.marked,Array.push_toList,List.map_append,
      List.map_singleton,List.mem_append,List.mem_singleton]
    rw [or_comm,eq_comm]

private theorem key_nonempty {key : Array UInt8} : key.isEmpty = false ↔ key ≠ #[] := by
  simp [Array.isEmpty]

private theorem add_ok {g : CodeGroup} {b : Builder} {row : Line} (at_ : g.members[b.keys.size]? = some (name,tag)) (model : Seen b)
    (rawAt : row.words[j+1]? = some raw) (ok : readBytes raw = .ok bs) :
    Builder.add g f j b row = .ok out ↔
      bs ≠ #[] ∧ bs ∉ b.keys.toList.map Prod.fst ∧ out = push b (bs,tag) := by
  rw [Builder.add,rawAt]
  simp only [ok,Except.tryCatch,invalidCodeRow,Vive.Surface.failAt,bind,Except.bind]
  rw [← key_nonempty,← model.marked,Std.HashSet.mem_iff_contains]
  cases bs.isEmpty <;> cases b.seen.contains bs <;>
    simp [invalidCodeRow,Vive.Surface.failAt,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,at_,push,pure,Except.pure,eq_comm]

private theorem add_iff {g : CodeGroup} {b : Builder} (at_ : g.members[b.keys.size]? = some (name,tag)) (model : Seen b) :
    Builder.add g f j b row = .ok out ↔ ∃ bs, Cell j row bs ∧
      bs ∉ b.keys.toList.map Prod.fst ∧ out = push b (bs,tag) := by
  constructor
  · intro h
    cases cell : row.words[j+1]? with
    | none => simp [Builder.add,cell,invalidCodeRow,Vive.Surface.failAt] at h
    | some raw =>
      cases decoded : readBytes raw with
      | error e => simp [Builder.add,cell,decoded,Except.tryCatch,invalidCodeRow,Vive.Surface.failAt,bind,Except.bind] at h
      | ok bs =>
        obtain ⟨nonempty,fresh,rfl⟩ := (add_ok at_ model cell decoded).mp h
        exact ⟨bs,⟨nonempty,raw,cell,Grammar.ByteCells.decode_iff.mp decoded⟩,fresh,rfl⟩
  · rintro ⟨bs,⟨nonempty,raw,cell,decoded⟩,fresh,rfl⟩
    exact (add_ok at_ model cell (Grammar.ByteCells.decode_iff.mpr decoded)).mpr ⟨nonempty,fresh,rfl⟩

private theorem Seen.fold {g : CodeGroup} {es : List (String × Nat)} {rs : List Line}
    (h : Seen b) (remaining : g.members.toList.drop b.keys.size = es) (same : es.length = rs.length) :
    (∃ s, rs.foldlM (Builder.add g f j) b = .ok s ∧ s.keys.toList = out) ↔
    ∃ ks, Mapped j es rs ks ∧ out = b.keys.toList ++ ks ∧ (out.map Prod.fst).Nodup := by
  induction rs generalizing b es with
  | nil =>
    cases es with
    | cons _ _ => contradiction
    | nil =>
      constructor
      · rintro ⟨_,ok,rfl⟩
        cases ok
        exact ⟨[],.empty,by simp,h.unique⟩
      · rintro ⟨_,rel,rfl,_⟩
        cases rel
        exact ⟨b,rfl,by simp⟩
  | cons row rs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨name,tag⟩ := e
      have length : es.length = rs.length := Nat.succ.inj same
      have point : g.members[b.keys.size]? = some (name,tag) := by
        have eq := congrArg (·[0]?) remaining
        simpa using eq
      have tail (bs : Array UInt8) : g.members.toList.drop (push b (bs,tag)).keys.size = es := by
        have eq := congrArg (List.drop 1) remaining
        simpa [push,List.drop_drop] using eq
      rw [List.foldlM_cons]
      constructor
      · rintro ⟨s,ok,eq⟩
        obtain ⟨mid,added,done⟩ := bind_ok ok
        obtain ⟨bs,cell,fresh,rfl⟩ := (add_iff point h).mp added
        obtain ⟨ks,rest,end_,nodup⟩ := (ih (h.next fresh) (tail bs) length).mp ⟨s,done,eq⟩
        exact ⟨(bs,tag)::ks,.next cell rest,by simpa [push] using end_,nodup⟩
      · rintro ⟨_,plan,end_,unique⟩
        cases plan with
        | @next _ bs _ _ ks _ _ cell rest =>
          have fresh : bs ∉ b.keys.toList.map Prod.fst := by
            rw [end_,List.map_append] at unique
            exact fun mem => (List.pairwise_append.mp unique).2.2 _ mem _ (.head _) rfl
          obtain ⟨s,ok,eq⟩ := (ih (h.next fresh) (tail bs) length).mpr ⟨ks,rest,by simpa [push] using end_,unique⟩
          rw [(add_iff point h).mpr ⟨bs,cell,fresh,rfl⟩]
          exact ⟨s,ok,eq⟩

theorem rowKeys_iff {g : CodeGroup} {rs : Array Line} (same : g.members.size = rs.size-1) :
    (∃ s, rs.foldlM (Builder.add g f j) {} (start:=1) = .ok s ∧ s.keys.toList = out) ↔
      Mapped j g.members.toList (rs.toList.drop 1) out ∧ (out.map Prod.fst).Nodup := by
  have start : Seen {} := ⟨by simp,by simp⟩
  have shape : g.members.toList.length = (rs.toList.drop 1).length := by simpa
  have eq := start.fold (f:=f) (j:=j) (out:=out) rfl shape
  have tail : (rs.extract 1 rs.size).toList = rs.toList.drop 1 := by
    rw [Array.toList_extract,List.extract]
    apply List.take_of_length_le
    simp
  rw [Array.foldlM_start_stop,←Array.foldlM_toList,tail,eq]
  constructor
  · rintro ⟨_,h,rfl,unique⟩; exact ⟨h,unique⟩
  · rintro ⟨h,unique⟩; exact ⟨out,h,rfl,unique⟩

end Lookup

end ViveProofs.Parser.Family
