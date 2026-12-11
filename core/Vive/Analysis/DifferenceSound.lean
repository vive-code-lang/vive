-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison.Proof
import Vive.Analysis.Difference

namespace Vive.Analysis.Difference

abbrev Values := Value → Nat
def Gap.Holds (v : Values) (g : Gap) := v g.low + g.width ≤ v g.high
def Difference.Holds (v : Values) (d : Difference) := v d.result + v d.low ≤ v d.high
structure Valid (v : Values) (f : Facts) : Prop where
  gaps : ∀ g ∈ f.gaps, g.Holds v
  definitions : ∀ d ∈ f.definitions, d.Holds v

theorem fold_preserves {P : β → Prop} (xs : List α) (init : P b)
    (step : ∀ x ∈ xs, ∀ a, P a → P (f a x)) : P (xs.foldl f b) := by
  induction xs generalizing b with
  | nil => exact init
  | cons x xs ih => exact ih (step x (by simp) _ init) (fun y hy => step y (by simp [hy]))

private theorem explicit_sound (valid : Valid v f) (hit : f.explicit a b = some n) : v a+n ≤ v b := by
  have holds := valid.gaps
  unfold Facts.explicit at hit
  generalize f.gaps = gs at hit holds
  induction gs with
  | nil => contradiction
  | cons g rest ih =>
    cases h : g.low == a && g.high == b <;> simp_all [Facts.explicit.find,Gap.Holds]

theorem bound_sound (zero : v .zero = 0) (valid : Valid v f)
    (hit : f.bound a b = some n) : v a+n ≤ v b := by
  unfold Facts.bound at hit
  split at hit
  · rename_i k first
    cases hit; exact explicit_sound valid first
  · split at hit <;> try contradiction
    rename_i h
    cases hit
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h <;> simp_all [beq_iff_eq]
    · obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp h
      have := explicit_sound valid hk
      omega

theorem covered_valid (zero : v .zero = 0) (valid : Valid v incoming)
    (covered : stored.coveredBy incoming = true) : Valid v stored := by
  rcases Bool.or_eq_true_iff.mp covered with same | covered
  · exact (beq_iff_eq.mp same) ▸ valid
  obtain ⟨gaps,defs⟩ := Bool.and_eq_true_iff.mp covered
  constructor
  · intro g mem
    have bound := List.all_eq_true.mp gaps g mem
    cases h : incoming.bound g.low g.high with
    | none => simp [h] at bound
    | some n =>
      have fit : g.width ≤ n := by simpa [h] using bound
      have higher := bound_sound zero valid h
      dsimp [Gap.Holds]
      omega
  · intro d member
    exact valid.definitions _ (List.contains_iff_mem.mp (List.all_eq_true.mp defs d member))

theorem meet_right (zero : v .zero = 0) (valid : Valid v b) : Valid v (meet a b) := by
  constructor
  · intro g hg
    rcases List.mem_append.mp hg with left | right
    · obtain ⟨e,_,h⟩ := List.mem_filterMap.mp left
      obtain ⟨n,hit,rfl⟩ := Option.map_eq_some'.mp h
      have := bound_sound zero valid hit
      simp only [Gap.Holds]; omega
    · obtain ⟨e,mem,h⟩ := List.mem_filterMap.mp right
      split at h <;> try contradiction
      obtain ⟨n,_,rfl⟩ := Option.map_eq_some'.mp h
      have := valid.gaps _ mem
      simp only [Gap.Holds] at *; omega
  · intro d h
    exact valid.definitions d (List.contains_iff_mem.mp (List.mem_filter.mp h).2)

private theorem insert_sound (edge : e.Holds v) (good : ∀ g ∈ gs, g.Holds v) :
    ∀ g ∈ insert e gs, g.Holds v := by
  induction gs with
  | nil => simpa [insert] using edge
  | cons h hs ih =>
    have hh := good h (by simp)
    have tail := fun g hg => good g (List.mem_cons_of_mem h hg)
    simp only [insert]; split
    · rename_i same
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp same
      simp only [List.forall_mem_cons]
      refine ⟨?_,tail⟩
      simp only [Gap.Holds,beq_iff_eq.mp l,beq_iff_eq.mp r] at *; omega
    · exact List.forall_mem_cons.mpr ⟨hh,ih tail⟩

theorem add_sound (valid : Valid v f) (edge : g.Holds v) : Valid v (f.add g) := by
  unfold Facts.add; split
  · exact valid
  · refine ⟨?_,valid.definitions⟩
    apply fold_preserves (P := fun gs => ∀ e ∈ gs, Gap.Holds v e) _ valid.gaps
    intro l hl gs hgs
    have left : v l.low+l.width ≤ v g.low := by
      rcases List.mem_cons.mp hl with rfl | h
      · simp
      · obtain ⟨h,same⟩ := List.mem_filter.mp h
        simpa [Gap.Holds,beq_iff_eq.mp same] using valid.gaps l h
    apply fold_preserves (P := fun gs => ∀ e ∈ gs, Gap.Holds v e) _ hgs
    intro r hr gs hgs
    split
    · exact hgs
    · apply insert_sound _ hgs
      have right : v g.high+r.width ≤ v r.high := by
        rcases List.mem_cons.mp hr with rfl | h
        · simp
        · obtain ⟨h,same⟩ := List.mem_filter.mp h
          simpa [Gap.Holds,beq_iff_eq.mp same] using valid.gaps r h
      simp only [Gap.Holds] at *; omega

theorem resolve_sound (zero : v .zero = 0) (valid : Valid v f) : Valid v f.resolve := by
  apply fold_preserves _ valid
  intro d member acc h; split
  · rename_i n found
    have lower := explicit_sound h found
    have rel := valid.definitions d member
    apply add_sound h
    simp only [Difference.Holds,Gap.Holds,zero,Nat.zero_add] at *; omega
  · exact h

theorem order_sound (zero : v .zero = 0) (valid : Valid v f) (edge : rel.holds (v a) (v b)) :
    Valid v (f.order a b rel) := by
  cases rel <;> simp only [Facts.order,Core.IR.WordRelation.holds] at *
  all_goals first | exact valid | (apply add_sound valid; simp only [Gap.Holds]; omega) | skip
  split
  · rename_i hit
    obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp hit
    have := bound_sound zero valid hn
    apply add_sound valid; simp only [Gap.Holds]; omega
  · exact valid

theorem rename_sound (valid : Valid v f) (keeps : ∀ a b, name a = some b → w b = v a) :
    Valid w (f.rename name) := by
  constructor
  · intro e h
    obtain ⟨g,mem,h⟩ := List.mem_filterMap.mp h
    obtain ⟨l,hl,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some.mp h
    cases h
    simpa [Gap.Holds,keeps _ _ hl,keeps _ _ hr] using valid.gaps g mem
  · intro e h
    obtain ⟨d,mem,h⟩ := List.mem_filterMap.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨l,hl,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some.mp h
    cases h
    simpa [Difference.Holds,keeps _ _ hx,keeps _ _ hl,keeps _ _ hr] using valid.definitions d mem

def Action.Permits (s t : Values) : Action → Prop
  | .keep => True
  | .establish a b k => t a + k ≤ t b
  | .copy d src => t d ≤ s src ∧ t src = s src
  | .subtract d a b => s a ≤ s b → t d+t a ≤ t b
  | .advance d src n => t d ≤ s src+n
  | .compare a b rel => rel.holds (t a) (t b)
  | .retreat d src n => n ≤ s src → t d + n ≤ s src ∧
      (d ≠ src → t src = s src)

theorem transfer_sound {tr : Transfer} {before after : Values} (beforeZero : before .zero = 0) (afterZero : after .zero = 0)
    (valid : Valid before f) (same : ∀ x, x.untouched tr.writes = true → after x = before x)
    (act : tr.action.Permits before after) : Valid after (tr.apply f) := by
  have kept : Valid after (f.kill tr.writes) := by
    have keptGap (e : Gap) (h : e ∈ (f.kill tr.writes).gaps) :
        e ∈ f.gaps ∧ e.low.untouched tr.writes = true ∧ e.high.untouched tr.writes = true := by
      unfold Facts.kill at h; split at h
      · rename_i nil; have eq := beq_iff_eq.mp nil
        exact ⟨h,by cases e.low <;> simp [Value.untouched,eq],by cases e.high <;> simp [Value.untouched,eq]⟩
      · exact (List.mem_filter.mp h).imp_right Bool.and_eq_true_iff.mp
    constructor
    · intro g hg; obtain ⟨h,l,r⟩ := keptGap g hg
      simpa [Gap.Holds,same _ l,same _ r] using valid.gaps g h
    · intro d hd
      have h : d ∈ f.definitions ∧ d.result.untouched tr.writes = true ∧ d.low.untouched tr.writes = true ∧ d.high.untouched tr.writes = true := by
        unfold Facts.kill at hd; split at hd
        · rename_i nil; have eq := beq_iff_eq.mp nil
          exact ⟨hd,by cases d.result <;> simp [Value.untouched,eq],by cases d.low <;> simp [Value.untouched,eq],by cases d.high <;> simp [Value.untouched,eq]⟩
        · obtain ⟨m,h⟩ := List.mem_filter.mp hd
          simpa only [Bool.and_eq_true_iff,and_assoc] using And.intro m h
      simpa [Difference.Holds,same _ h.2.1,same _ h.2.2.1,same _ h.2.2.2] using valid.definitions d h.1
  cases action : tr.action <;> simp only [Transfer.apply,action,Id.run,Action.Permits] at *
  case keep => exact kept
  case establish => exact resolve_sound afterZero (add_sound kept act)
  case copy dst src =>
    have gap := add_sound kept (g := ⟨dst,src,0⟩) (by simpa [Gap.Holds,act.2] using act.1)
    refine ⟨gap.gaps,?_⟩
    intro d hd; rcases List.mem_append.mp hd with h | h
    · obtain ⟨x,hx,h⟩ := List.mem_filterMap.mp h
      split at h <;> try contradiction
      rename_i hit
      obtain ⟨⟨r,l⟩,b⟩ := (Bool.and_eq_true_iff.mp hit).imp_left Bool.and_eq_true_iff.mp
      cases h
      have old := valid.definitions x hx
      simp only [Difference.Holds,beq_iff_eq.mp r,same _ l,same _ b] at *
      omega
    · exact kept.definitions _ h
  case subtract d a b =>
    split
    · rename_i ordered
      obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp ordered
      have := bound_sound beforeZero valid hn
      refine ⟨kept.gaps,List.forall_mem_cons.mpr ⟨act (by omega),kept.definitions⟩⟩
    · exact kept
  case retreat d src n =>
    split
    · exact kept
    · rename_i guard
      have someBound : (f.bound .zero src).any (n ≤ ·) = true := by simpa using guard
      obtain ⟨k,bound,enough⟩ : ∃ k, f.bound .zero src = some k ∧ n ≤ k := by
        cases found : f.bound .zero src <;> simp_all
      have lower := bound_sound beforeZero valid bound
      have ⟨delta,source⟩ := act (by simp only [beforeZero,Nat.zero_add] at lower; exact Nat.le_trans enough lower)
      apply fold_preserves
      · split
        · exact kept
        · rename_i distinct
          apply add_sound kept
          simpa [Gap.Holds,source (by simpa using distinct)] using delta
      · intro e he acc h
        split
        · rename_i selected
          obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp selected
          have old := valid.gaps e he
          apply add_sound h
          simp only [Gap.Holds,beq_iff_eq.mp lo,same _ hi] at *
          omega
        · exact h
  case advance d src n =>
    apply fold_preserves _ kept
    intro e he acc h; split
    · rename_i hit
      obtain ⟨⟨l,w⟩,r⟩ := (Bool.and_eq_true_iff.mp hit).imp_left Bool.and_eq_true_iff.mp
      have old := valid.gaps e he
      have enough := of_decide_eq_true w
      apply add_sound h
      simp only [Gap.Holds,beq_iff_eq.mp l,same _ r] at *
      omega
    · exact h
  case compare => exact resolve_sound afterZero (order_sound afterZero (order_sound afterZero kept act) (Core.IR.WordRelation.flip_sound act))

end Vive.Analysis.Difference
