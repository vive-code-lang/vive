-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Resolution

/-! Derive the declarative call rule from the production resolver. The
    client can relate an earlier operand scope to final storage at just
    the positions actually used by this call. -/
namespace Vive.Core.Check.CallTyping

structure Scope (p : Program) (d : Proc) (xs : List Actual) (g : Typing.Env) : Prop where
  records : g.record = findDecl? p.records Record.name
  params : g.caller.params = d.params
  origin : g.caller.origin = d.origin
  types : ∀ i ∈ indices xs, g.ty i = (slotAt d i).ty
  brands : ∀ i ∈ indices xs, (g.slot i).brand = (slotAt d i).brand

theorem scope_self (records : findDecl? c.records Record.name = findDecl? p.records Record.name) :
    Scope p d xs (Typing.env c d plan) := by
  have slot (i : Nat) : (Typing.env c d plan).slot i = slotAt d i := by
    rw [←indexedSlot]
    cases hit : d.slots.toArray[i]? <;> simp only [Typing.env,Typing.Env.slot,getElem!_def,hit] <;> rfl
  exact ⟨records,rfl,rfl,fun i _ => congrArg (fun s : Slot => s.ty) (slot i),fun i _ => congrArg Slot.brand (slot i)⟩

private theorem original (h : (j,s) ∈ (indices xs).zip fs) :
    j ∈ indices xs ∧ ∃ w, ((j,w),s) ∈ xs.zip fs := by
  induction xs generalizing fs with
  | nil => contradiction
  | cons a xs ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      rcases List.mem_cons.mp h with same | m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        exact ⟨.head _,a.2,.head _⟩
      · obtain ⟨mem,w,eq⟩ := ih m
        exact ⟨.tail _ mem,w,.tail _ eq⟩

private theorem index (seq : Sequence i xs fs) (hit : a ∈ rows bs xs fs) : a.slot ∈ indices xs := by
  induction seq with
  | nil => contradiction
  | cons _ _ ih =>
    rcases List.mem_cons.mp hit with rfl | m
    · exact .head _
    · exact .tail _ (ih m)

private theorem paired (seq : Sequence i xs fs) (found : (x,s) ∈ xs.zip fs) :
    WindowActual.mk x.1 (s.ty.subst bs) x.2 ∈ rows bs xs fs := by
  induction seq with
  | nil => contradiction
  | cons _ _ ih =>
    rcases List.mem_cons.mp found with eq|mem
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .head _
    · exact .tail _ (ih mem)

theorem Checks.application (h : Checks p d f ts xs) (seq : Sequence 0 xs f.args) (scope : Scope p d xs g) :
    Typing.Application g f ts (indices xs) (projections xs) := by
  obtain ⟨perm,position⟩ := h.permissions seq
  unfold Typing.Application
  rw [seq.actuals]
  refine ⟨h.size,seq.width,?_,seq.unique,?_,?_,?_,perm.2⟩
  · rw [scope.records,scope.params]
    exact h.formed
  · rintro ⟨j,s⟩ m
    obtain ⟨idx,w,mem⟩ := original m
    obtain ⟨brand,result⟩ := h.frame _ mem
    change Brand g.caller f (g.slot j) s ∧ ((!s.live ∧ (g.ty j).isWindow) → g.ty j = s.ty.subst (f.params.zip ts))
    rw [scope.types j idx]
    refine ⟨?_,fun hold => (result hold).1⟩
    unfold Brand
    rw [scope.brands j idx,scope.origin]
    exact brand
  · intro w m
    obtain ⟨j,a,s,pos,cell,inside,win,byte⟩ := seq.window m
    rw [Nat.zero_add] at pos
    have live : s.live := by
      cases isLive : s.live
      · have term := paired (bs := f.params.zip ts) seq inside
        have view := seq.bytes term (by simp [win])
        have actual := Ty.byteView_actual view (perm.1 _ term)
        have whole : (slotAt d a.1).ty.isWindow := by simp [Ty.isWindow,actual]
        have gone := (h.frame _ inside).2 ⟨by simp [isLive],whole⟩
        rw [win] at gone
        cases gone.2
      · rfl
    refine ⟨s,pos ▸ cell,live,?_⟩
    intro arg used law occur
    have holds : f.positionUses s.name := List.any_eq_true.mpr ⟨arg,used,by
      simpa [Bool.and_eq_true,Bool.or_eq_true,occur,or_assoc] using law⟩
    exact checked_position_unprojected position cell holds w m pos
  · intro a hit
    rw [scope.types a.slot (index seq hit)]
    exact ⟨(Ty.acceptsCallArg_iff _ _).mp (perm.1 a hit),seq.bytes hit⟩

end Vive.Core.Check.CallTyping
