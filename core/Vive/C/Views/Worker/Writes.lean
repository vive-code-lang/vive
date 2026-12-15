-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Width
import Vive.C.Views.Worker.Labels

/-! Track the objects a direct transfer can change in the
    automatic frame. Byte stores update their backing allocation. -/
namespace Vive.C.Views
variable {vars : Vars} {s : Slots} {f u : Frame} {b : Block}

def Transfer.Action.output : Transfer.Action → Option Scalar.Place
  | .load p => some p
  | .store _ => none

def Block.output : Block → Option Scalar.Place
  | .assign p .. | .equal p .. => some p
  | .packed t => t.action.output
  | .byte _ t => t.action.output
  | _ => none

inductive Update (vars : Vars) (s : Slots) : Block → Slots → Prop where
  | same : Update vars s code s
  | compound {u : Compound} (ok : Compound.Replaced vars (u.writes vars) s t) : Update vars s (.compound u) t
  | word (target : code.output = some p) (put : putWord vars s p n = some t) : Update vars s code t
  | view {w : Call.ByteWindow} (dst : view? vars w.dst = some i) : Update vars s (.window w yes no) (s.set! i (some (.view child)))
  | ref (made : capture vars s dst src = some t) : Update vars s (.borrow dst src label) t

theorem captured (h : capture vars s dst src = some t) :
    ∃ i j x, loan? vars dst = some i ∧ word? vars src = some j ∧ readWord s j = some x ∧
      i < s.size ∧ t = s.set! i (some (.loan (some j) x)) := by
  obtain ⟨i,dst_,tail⟩ := Option.bind_eq_some.mp h
  obtain ⟨j,src_,more⟩ := Option.bind_eq_some.mp tail
  obtain ⟨x,read,next⟩ := Option.bind_eq_some.mp more
  obtain ⟨_,inside,eq⟩ := Option.bind_eq_some.mp next
  cases eq
  exact ⟨i,j,x,dst_,src_,read,by unfold guard at inside; split at inside <;> first | assumption | contradiction,rfl⟩

private theorem byte_step {t : Transfer} (h : C.Views.access vars cond_ t s m = some u) :
    u.label ∈ t.success :: t.failure.toList ∧ Update vars s (.byte cond_ t) u.slots := by
  obtain ⟨test_,_,tail⟩ := Option.bind_eq_some.mp h
  cases test_
  · obtain ⟨dst,eq,e⟩ := Option.bind_eq_some.mp tail
    cases e
    exact ⟨by simp [eq],.same⟩
  · obtain ⟨idx,_,lookup⟩ := Option.bind_eq_some.mp tail
    split at lookup
    all_goals
      obtain ⟨_,_,more⟩ := Option.bind_eq_some.mp lookup
      obtain ⟨_,_,last⟩ := Option.bind_eq_some.mp more
      obtain ⟨_,write,e⟩ := Option.bind_eq_some.mp last
      cases e
    · exact ⟨.head _,.word (by simp_all [Block.output,Transfer.Action.output]) write⟩
    · exact ⟨.head _,.same⟩

private theorem packed_step {t : Packed} (h : C.Views.packed host vars s m t = some u) :
    u.label ∈ t.success :: (t.refusal.map Prod.snd).toList ∧ Update vars s (.packed t) u.slots := by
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
      exact ⟨by simp,.same⟩
  | none =>
    change t.apply _ _ _ _ _ _ = _ at res
    unfold Packed.apply at res
    split at res
    all_goals
      obtain ⟨_,_,more⟩ := Option.bind_eq_some.mp res
      obtain ⟨_,_,last⟩ := Option.bind_eq_some.mp more
      obtain ⟨_,write,eq⟩ := Option.bind_eq_some.mp last
      cases eq
    · exact ⟨.head _,.word (by simp_all [Block.output,Transfer.Action.output]) write⟩
    · exact ⟨.head _,.same⟩

theorem Block.successor (run_ : b.eval vars s heap = some (.running u)) :
    u.label ∈ b.targets ∧ Update vars s b u.slots := by
  cases b with
  | compound t =>
    obtain ⟨⟨loc,row⟩,ran,eq⟩ := Option.bind_eq_some.mp run_
    cases Option.some.inj eq
    obtain ⟨next,bound⟩ := Compound.outcome ran
    exact ⟨next,.compound bound⟩
  | seeking _ | prefixScan _ | spanCopy _ | lanes _ | scan _ | mapping _ | affine _ | rectangle _ | fill _ | preheader _ | opening _ | mark _ | increment _ | relocate _ | memmove _ | call _ | tiled _ | counted _ | product _ | calculation _ => cases run_
  | ret _ => cases run_
  | jump l => cases run_; exact ⟨.head _,.same⟩
  | window w y n =>
    obtain ⟨_,_,result⟩ := Option.bind_eq_some.mp run_
    split at result
    · cases result; exact ⟨by simp [Block.targets],.same⟩
    · obtain ⟨_,dst,ret⟩ := Option.bind_eq_some.mp result
      cases ret; exact ⟨.head _,.view dst⟩
  | borrow p q l =>
    obtain ⟨_,cap,ret⟩ := Option.bind_eq_some.mp run_
    cases ret
    exact ⟨.head _,.ref cap⟩
  | equal p x y l =>
    obtain ⟨_,_,left⟩ := Option.bind_eq_some.mp run_
    obtain ⟨_,_,right⟩ := Option.bind_eq_some.mp left
    obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp right
    obtain ⟨_,write,ret⟩ := Option.bind_eq_some.mp next
    cases ret
    exact ⟨.head _,.word rfl write⟩
  | assign p e l =>
    obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp run_
    obtain ⟨_,write,ret⟩ := Option.bind_eq_some.mp next
    cases ret
    exact ⟨.head _,.word (by simp_all [Block.output,Transfer.Action.output]) write⟩
  | branch c y n =>
    obtain ⟨flag,_,eq⟩ := Option.bind_eq_some.mp run_
    cases eq
    exact ⟨by cases flag <;> simp [Block.targets],.same⟩
  | byte cond t =>
    obtain ⟨_,access_,eq⟩ := Option.bind_eq_some.mp run_
    cases eq
    exact byte_step access_
  | packed t =>
    obtain ⟨_,packed_,eq⟩ := Option.bind_eq_some.mp run_
    cases eq
    exact packed_step packed_

private theorem Normalized.nonword (state : Normalized vars s) (v : Value) (other : ∀ x, v ≠ .word x) :
    Normalized vars (s.set! i (some v)) := by
  intro j x seen
  by_cases eq : i = j
  · subst j
    have inside : i < s.size := by simpa using (Array.getElem?_eq_some_iff.mp seen).1
    simp [inside,other] at seen
  · exact state (by simpa [eq] using seen)

theorem Normalized.statement (state : Normalized vars s) (ran : b.eval vars s heap = some (.running f)) :
    Normalized vars f.slots := by
  have change_ := (Block.successor ran).2
  generalize f.slots = after at *
  cases change_ with
  | same => intro i x h; exact state h
  | compound bound =>
    intro i x h
    rcases bound i with kept | ⟨_,_,⟨xs,hit⟩ | ⟨_,_,wide⟩⟩
    · exact state (kept ▸ h)
    · rw [hit] at h; cases h
    · simp [Fits,wide]
  | word _ put => intro i x h; exact state.put put h
  | view _ => intro j x seen; exact state.nonword _ (by simp) seen
  | ref cap =>
    obtain ⟨i,_,_,_,_,_,_,rfl⟩ := captured cap
    intro j x seen; exact state.nonword _ (by simp) seen

end Vive.C.Views
