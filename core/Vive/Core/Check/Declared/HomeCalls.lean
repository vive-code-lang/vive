-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.Homes
import Vive.Core.Check.Elaboration.Target

/-! Operand evaluation issues typed product homes before materializing
    temporary call slots. The table of shared descriptors addresses
    only the temporary suffix. -/
namespace Vive.Core.Check.Homes
open Result Elaboration

private def plain (xs : List Slot) := ∀ s ∈ xs, s.placeHome = none

structure Temps (base now : Array Slot) (m : CallLoans) : Prop where
  shape : ∃ xs, now.toList = base.toList ++ xs ∧ plain xs
  indices : ∀ (i n), base.size ≤ n → base.size ≤ m.getD i n

theorem Temps.initial (xs : Array Slot) : Temps xs xs {} :=
  ⟨⟨[],by simp,by simp [plain]⟩,by simp⟩

theorem Temps.size (ok : Temps base now m) : base.size ≤ now.size := by
  obtain ⟨_,eq,_⟩ := ok.shape
  simpa only [←Array.length_toList,eq,List.length_append] using Nat.le_add_right base.toList.length _

theorem Temps.record (ok : Temps base now m) (k : LoanKey) (bound : base.size ≤ i) :
    Temps base now (m.insert k i) := by
  refine ⟨ok.shape,fun j n h => ?_⟩
  rw [Std.HashMap.getD_insert]
  split
  · exact bound
  exact ok.indices _ _ h

theorem Temps.push (ok : Temps base now m) (s : Slot) (none_ : s.placeHome = none) :
    Temps base (now.push s) m := by
  obtain ⟨xs,eq,plain_⟩ := ok.shape
  exact ⟨⟨xs ++ [s],by simp [eq],List.forall_mem_append.mpr ⟨plain_,by simp [none_]⟩⟩,ok.indices⟩

private theorem tail_modify (xs ys : List α) (i : Nat) (f : α → α) (after : xs.length ≤ i) :
    (xs ++ ys).modify i f = xs ++ ys.modify (i - xs.length) f := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at after
    | succ i =>
      have h := ih i (by simpa using after)
      simp [List.modify] at h ⊢
      exact h

private def upgradeTo (ty : Ty) (s : Slot) := {s with ty}

private theorem upgrade_plain (ok : plain xs) (i : Nat) : plain (xs.modify i (upgradeTo ty)) := by
  induction xs generalizing i with
  | nil => rw [List.modify_eq_self (by simp)]; exact ok
  | cons x xs ih =>
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp ok
    cases i with
    | zero => exact List.forall_mem_cons.mpr ⟨one,tail⟩
    | succ n => exact List.forall_mem_cons.mpr ⟨one,ih tail n⟩

theorem Temps.upgrade (ok : Temps base now m) (i : LoanKey) :
    Temps base (now.modify (m.getD i now.size) (upgradeTo ty)) m := by
  obtain ⟨xs,eq,plain_⟩ := ok.shape
  have bound : base.toList.length ≤ m.getD i now.size := by simpa only [Array.length_toList] using ok.indices i _ ok.size
  refine ⟨⟨xs.modify (m.getD i now.size - base.toList.length) (upgradeTo ty),?_,upgrade_plain plain_ _⟩,ok.indices⟩
  rw [Array.toList_modify,eq,tail_modify _ _ _ _ bound]

theorem Temps.valid (ok : Temps base now m) : Appends rs origin (frame base) (frame now) plan plan := by
  obtain ⟨xs,eq,no⟩ := ok.shape
  simp only [frame,eq,List.map_append]
  exact .plain _ _ (List.forall_mem_map.mpr no)

theorem updated (xs : Array Slot) (n) (v) :
    frame (xs.set! n {xs[n]! with origins := v}) = frame xs := by
  apply List.ext_getElem?
  intro i
  simp only [frame,List.getElem?_map,Array.getElem?_toList,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
  by_cases eq : n = i
  · subst i
    by_cases bound : n < xs.size
    · rw [if_pos rfl,if_pos bound,getElem!_pos xs n bound,getElem?_pos xs n bound]; rfl
    · simp [bound,getElem?_neg xs n bound]
  · simp [eq]

private theorem initialArg {b tmp : Builder} {d : Proc} (prior : Appends rs d.layoutSite ys (frame b.slots) plan b.plan)
    (used : b.literal d site token = .ok (tmp,t))
    (placed : PlaceOperands.actual rs d site tmp.toBuilder base formal copy = .ok (places,n)) :
    Appends rs d.layoutSite ys (frame places.slots) plan places.plan :=
  prior.trans ((literal used).trans (actual placed))

set_option maxHeartbeats 800000 in
theorem call (hit : prepareCall p scope methods d visible b site pc inv names = .ok out) :
    Appends p.records d.layoutSite (frame b.slots) (frame out.slots) b.plan out.plan := by
  unfold prepareCall at hit
  obtain ⟨spec,src,edge⟩ := inv
  obtain ⟨⟨key,spelled⟩,rest⟩ := target_selected hit
  obtain ⟨callee,_,rest⟩ := bind_ok rest
  obtain ⟨tokens,_,rest⟩ := bind_ok rest
  obtain ⟨⟨firstB,bounds⟩,first,rest⟩ := bind_ok rest
  let ready (next : Builder) := Appends p.records d.layoutSite (frame b.slots) (frame next.slots) b.plan next.plan
  have left : ready firstB := by
    apply forIn_inv first (fun st => ready st.1) (.refl _)
    rintro ⟨token,formal⟩ _ ⟨builder,targets⟩ _ prior ok
    dsimp only at ok
    split at ok
    · cases Except.ok.inj ok; exact prior
    · obtain ⟨⟨tmp,t⟩,used,ok⟩ := bind_ok ok
      obtain ⟨⟨places,n⟩,place,ok⟩ := bind_ok ok
      cases Except.ok.inj ok
      exact initialArg prior used place
  obtain ⟨ops,_,rest⟩ := bind_ok rest
  obtain ⟨types,_,rest⟩ := bind_ok rest
  obtain ⟨⟨actuals,secondB,loans,drops,targets⟩,second,rest⟩ := bind_ok rest
  have inner : Temps firstB.slots secondB.slots loans ∧ firstB.plan = secondB.plan := by
    apply forIn_inv second (fun st => Temps firstB.slots st.2.1.slots st.2.2.1 ∧ firstB.plan = st.2.1.plan) ⟨.initial _,rfl⟩
    rintro ⟨⟨operand,formal⟩,pos⟩ _ ⟨_,work,stored,ds,ns⟩ _ prior ok
    obtain ⟨prior,parts⟩ := prior
    dsimp only at ok prior
    repeat' first
      | cases Except.ok.inj ok
        refine ⟨?_,parts⟩
        first
        | exact prior
        | exact prior.push _ rfl
        | split <;> first | exact prior.push _ rfl | exact (prior.push _ rfl).push _ rfl
        | exact prior.upgrade _
        | exact (prior.push _ rfl).record _ (prior.indices _ _ prior.size)
      | obtain ⟨_,_,ok⟩ := bind_ok ok
      | split at ok
      | contradiction
  obtain ⟨finalB,third,rest⟩ := bind_ok rest
  have same : frame finalB.slots = frame secondB.slots ∧ finalB.plan = secondB.plan := by
    apply forIn_inv third (fun st => frame st.slots = frame secondB.slots ∧ st.plan = secondB.plan) ⟨rfl,rfl⟩
    intro token _ builder _ prior ok
    split at ok
    · obtain ⟨i,_,ok⟩ := bind_ok ok
      cases Except.ok.inj ok
      exact ⟨(updated builder.slots i _).trans prior.1,prior.2⟩
    · cases Except.ok.inj ok; exact prior
  have final : ready finalB := by
    unfold ready
    rw [same.1,same.2,←inner.2]
    exact left.trans inner.1.valid
  obtain ⟨op,_,done⟩ := bind_ok rest
  dsimp only at done
  repeat' first
    | cases Except.ok.inj done; exact final
    | obtain ⟨_,_,done⟩ := bind_ok done
    | split at done
    | contradiction

theorem line (hit : prepareLine p scope methods d visible names b pc site = .ok out) :
    Appends p.records d.layoutSite (frame b.slots) (frame out.slots) b.plan out.plan := by
  unfold prepareLine at hit
  obtain ⟨inv,_,rest⟩ := bind_ok hit
  cases inv with
  | some v =>
    exact call (by simpa only [bind_pure] using rest)
  | none =>
    obtain ⟨_,_,rest⟩ := bind_ok rest
    obtain ⟨⟨state,l⟩,inputs,rest⟩ := bind_ok rest
    have first : Appends p.records d.layoutSite (frame b.slots) (frame state.slots) b.plan state.plan := by
      apply forIn_inv inputs (fun st => Appends p.records d.layoutSite (frame b.slots) (frame st.1.slots) b.plan st.1.plan) (.refl _)
      intro i _ st _ before step
      obtain ⟨⟨builder,name⟩,lit,done⟩ := bind_ok step
      cases Except.ok.inj done
      exact before.trans (literal lit)
    obtain ⟨⟨places,site⟩,add,done⟩ := bind_ok rest
    cases Except.ok.inj done
    have placed := operation add
    exact first.trans placed

theorem visit {xs : List α} {step : (a : α) → a ∈ xs → σ → Result (ForInStep σ)}
    (run : forIn' xs start step = .ok out) (inv : σ → Prop) (initial : inv start)
    (push : ∀ a mem x y, inv x → step a mem x = .ok y → ∃ z, y = .yield z ∧ inv z) : inv out := by
  induction xs generalizing start with
  | nil => cases Except.ok.inj run; exact initial
  | cons x xs ih =>
    rw [List.forIn'_cons] at run
    obtain ⟨_,step,run⟩ := bind_ok run
    obtain ⟨_,rfl,ok⟩ := push _ _ _ _ initial step
    exact ih run ok (fun x h => push x (List.mem_cons_of_mem _ h))

theorem lines (hit : prepareLines p scope methods d names = .ok (b,index)) :
    Appends p.records d.layoutSite (frame (ValueInputs.bodyScope d).slots.toArray) (frame b.slots) {} b.plan := by
  unfold prepareLines foldLines at hit
  simp only [Std.Range.forIn'_eq_forIn'_range',bind_pure] at hit
  let initial := frame (ValueInputs.bodyScope d).slots.toArray
  apply visit hit (fun st => Appends p.records d.layoutSite initial (frame st.1.slots) {} st.1.plan) (.refl _)
  intro pos _ st _ ready step
  obtain ⟨_,run,step⟩ := bind_ok step
  obtain ⟨_,ok,run⟩ := bind_ok run
  cases Except.ok.inj step
  cases Except.ok.inj run
  exact ⟨_,rfl,ready.trans (line (of_mapError ok))⟩

end Vive.Core.Check.Homes
