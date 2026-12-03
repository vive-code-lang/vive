-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Width
import Vive.C.Views.Worker.Labels

/-! A direct transfer writes at most one scalar object in the
    automatic frame. Byte stores update their backing allocation. -/
namespace Vive.C.Views
variable {vars : Vars} {s : Slots} {f u : Frame} {b : Block}

def Update (vars : Vars) (s t : Slots) := s = t ∨ ∃ p n, putWord vars s p n = some t

private theorem byte_step {t : Transfer} (h : C.Views.access vars cond_ t s m = some u) :
    u.label ∈ t.success :: t.failure.toList ∧ Update vars s u.slots := by
  obtain ⟨test_,_,tail⟩ := Option.bind_eq_some.mp h
  cases test_
  · obtain ⟨dst,eq,e⟩ := Option.bind_eq_some.mp tail
    cases e
    exact ⟨by simp [eq],.inl rfl⟩
  · obtain ⟨idx,_,lookup⟩ := Option.bind_eq_some.mp tail
    split at lookup
    all_goals
      obtain ⟨_,_,more⟩ := Option.bind_eq_some.mp lookup
      obtain ⟨_,_,last⟩ := Option.bind_eq_some.mp more
      obtain ⟨_,write,e⟩ := Option.bind_eq_some.mp last
      cases e
    · exact ⟨.head _,.inr ⟨_,_,write⟩⟩
    · exact ⟨.head _,.inl rfl⟩

private theorem packed_step {t : Packed} (h : C.Views.packed host vars s m t = some u) :
    u.label ∈ t.success :: (t.refusal.map Prod.snd).toList ∧ Update vars s u.slots := by
  obtain ⟨i,_,rest⟩ := Option.bind_eq_some.mp h
  obtain ⟨v,_,tail⟩ := Option.bind_eq_some.mp rest
  obtain ⟨test_,found,res⟩ := Option.bind_eq_some.mp tail
  cases test_ with
  | some label =>
    cases res
    cases check : t.refusal with
    | none => simp [Packed.failure,check] at found
    | some test_ =>
      obtain ⟨cond_,dst⟩ := test_
      simp only [Packed.failure,check] at found
      obtain ⟨b,_,eq⟩ := Option.map_eq_some.mp found
      cases b <;> cases eq
      exact ⟨by simp,.inl rfl⟩
  | none =>
    change t.apply _ _ _ _ _ _ = _ at res
    unfold Packed.apply at res
    split at res
    all_goals
      obtain ⟨_,_,more⟩ := Option.bind_eq_some.mp res
      obtain ⟨_,_,last⟩ := Option.bind_eq_some.mp more
      obtain ⟨_,write,eq⟩ := Option.bind_eq_some.mp last
      cases eq
    · exact ⟨.head _,.inr ⟨_,_,write⟩⟩
    · exact ⟨.head _,.inl rfl⟩

theorem Block.successor (run_ : b.eval vars s heap = some (.running u)) :
    u.label ∈ b.targets ∧ Update vars s u.slots := by
  cases b with
  | call _ => cases run_
  | ret _ => cases run_
  | jump l => cases run_; exact ⟨.head _,.inl rfl⟩
  | assign p e l =>
    obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp run_
    obtain ⟨_,write,ret⟩ := Option.bind_eq_some.mp next
    cases ret
    exact ⟨.head _,.inr ⟨_,_,write⟩⟩
  | branch c y n =>
    obtain ⟨flag,_,eq⟩ := Option.bind_eq_some.mp run_
    cases eq
    exact ⟨by cases flag <;> simp [Block.targets],.inl rfl⟩
  | byte cond t =>
    obtain ⟨_,access_,eq⟩ := Option.bind_eq_some.mp run_
    cases eq
    exact byte_step access_
  | packed t =>
    obtain ⟨_,packed_,eq⟩ := Option.bind_eq_some.mp run_
    cases eq
    exact packed_step packed_

theorem Normalized.statement (state : Normalized vars s) (ran : b.eval vars s heap = some (.running f)) :
    Normalized vars f.slots := by
  rcases (Block.successor ran).2 with eq | ⟨_,_,put⟩
  · exact eq ▸ state
  · exact state.put put

end Vive.C.Views
