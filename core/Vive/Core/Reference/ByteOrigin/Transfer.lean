-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Operations

namespace Vive.Core.Reference.ByteOrigin
open Interleaving.Hosted (Stored)
variable {p : Checked} {q : CheckedProc} {s t params : Slots} {before next : List Nat} {tag : Bool}
variable {v : ByteView} {i j pc y n : Nat} {r : Row} {out : Effect}

theorem transported [Measure] (state : Every p q (scope p q params before s) (roots r) s)
    (matches_ : ∀ ids, routed p q tag i op = some ids → ScaledRoute p q s t i ids)
    (here : Present t[i]! v) : Permitted (scope p q params before s) (fromSlots p q r tag i op) (span p q i v) := by
  cases way : routed p q tag i op with
  | none => exact ⟨.unresolved,by simp [fromSlots,way],by trivial⟩
  | some ids =>
    obtain ⟨j,member,old⟩ := matches_ ids way v here
    obtain ⟨l,inside,source⟩ := state.derived old
    refine ⟨l,?_,source⟩
    simp only [fromSlots,way,Option.map_some',Option.getD_some,combine]
    exact List.mem_flatMap.mpr ⟨j,member,inside⟩

private theorem retired (recover : OctetLifetime.Recovered q s m j edit out) (found : Present out.slots[i]! v) :
    Present s[i]! v := by
  cases edit
  · rw [recover.shared.1] at found; exact found
  · obtain ⟨_,_,_,_,_,_,_,_,release,wrote,_⟩ := recover
    rw [wrote] at found
    rcases found.set with ⟨_,fromValue⟩|⟨_,prior⟩
    · cases release
      cases fromValue.spec with
      | buffer hit contains =>
        obtain ⟨_,_,rfl⟩ := Array.mem_map.mp hit
        cases contains
    · exact prior

private theorem expires [Measure] (h : scope p q params before s x v) (end_ : next = before.filter (· != j))
    (keep : ∀ i ∈ next, t[i]! = s[i]!) : scope p q params next t (expire j x) v := by
  cases x <;> try exact h
  rename_i k
  by_cases eq : k = j
  · simp [expire,eq,scope]
  · simp [expire,eq]
    obtain ⟨has,src,read,range⟩ := h
    have remaining : k ∈ next := by simp [end_,eq,has]
    exact ⟨remaining,src,(keep k remaining).trans read,range⟩

private theorem lending [Measure] (old : Every p q (scope p q params before s) (roots r) s)
    (unit : stride p q j = 1) (edge : OctetLifetime.transfer p q before next (.lendOctets j root) y n)
    (ran : runOp policy s m (.lendOctets j root) = .ok out) (at_ : Present out.slots[i]! v) :
    Permitted (scope p q params next out.slots) (if i = j then [.loan j] else roots r i) (span p q i v) := by
  obtain ⟨issued,keeps⟩ := Bool.and_eq_true_iff.mp edge
  obtain ⟨_,_,_,member,others⟩ := of_decide_eq_true issued
  have kept := OctetLifetime.preserve keeps ran
  have sub : ∀ i ∈ before, i ∈ next := by
    rw [others]; exact fun i h => (List.mem_filter.mp h).1
  obtain ⟨_,_,_,_,rfl⟩ := OctetLifetime.issue ran
  rcases at_.set with ⟨eq,value⟩ | ⟨other,was⟩
  · cases value.view
    subst i
    simp only [span, unit, extent_one]
    refine ⟨.loan j,by simp,member,_,?_,.refl _⟩
    obtain ⟨_,read,_⟩ := at_
    have size := Ownership.inFrame read
    simp [Array.set!_eq_setIfInBounds] at size
    simp [Array.set!_eq_setIfInBounds,CallInventory.value_eq_join,size]
  · rw [if_neg other]
    exact (old _ _ was).rebase (fun _ src => same_scope sub kept.slot src)

private theorem retiring [Measure] (old : Every p q (scope p q params before s) (roots r) s)
    (shape : OctetLifetime.Holds q s before) (unique : before.Nodup)
    (inv : OctetLifetime.Inventory base m (OctetLifetime.locals s before))
    (edge : OctetLifetime.transfer p q before next (.returnOctets j root edit) y n)
    (ran : runOp policy s m (.returnOctets j root edit) = .ok out) (at_ : Present out.slots[i]! v) :
    Permitted (scope p q params next out.slots) ((roots r i).map (expire j)) (span p q i v) := by
  obtain ⟨ending,keeps⟩ := Bool.and_eq_true_iff.mp edge
  obtain ⟨src,_,member,others⟩ := of_decide_eq_true ending
  have kept := OctetLifetime.preserve keeps ran
  obtain ⟨x,position,origin⟩ := old _ _ (retired (OctetLifetime.recovered src shape unique member inv ran) at_)
  exact ⟨expire j x,List.mem_map.mpr ⟨x,position,rfl⟩,expires origin others kept.slot⟩

theorem raw [Measure] (old : Every p q (scope p q params before s) (roots r) s)
    (shape : OctetLifetime.Holds q s before) (unique : before.Nodup)
    (inv : OctetLifetime.Inventory base m (OctetLifetime.locals s before))
    (unit : ∀ j src, op = .lendOctets j src → stride p q j = 1)
    (edge : OctetLifetime.transfer p q before next op y n) (ran : runOp policy s m op = .ok out) :
    Every p q (scope p q params next out.slots) (fun i => after p q r out.ok i op) out.slots := by
  intro i view here
  dsimp only
  unfold after
  split
  · exact lending old (unit _ _ rfl) edge ran here
  · exact retiring old shape unique inv edge ran here
  · contradiction
  · rename_i notLend notReturn _
    have stationary : OctetLifetime.staticStep op := by
      unfold OctetLifetime.staticStep
      split
      · exact (notLend _ _ rfl).elim
      · exact (notReturn _ _ _ rfl).elim
      · rfl
    obtain ⟨rfl,same⟩ := OctetLifetime.steady stationary edge
    have slots := (OctetLifetime.preserve same ran).slot
    have acquired := transported (q := q) old (fun _ test => paths test ran) here
    exact acquired.rebase (fun _ src => same_scope (fun _ e => e) slots src)

theorem StoredAt.primitive [Measure] (state : StoredAt p q params pc s) (plan : Body p q) (life : OctetLifetime.Body p q)
    (own : OctetLifetime.Holds q s (OctetLifetime.active q pc))
    (inv : OctetLifetime.Inventory base m (OctetLifetime.locals s (OctetLifetime.active q pc)))
    (width : s.size = q.decl.slots.length) (typed : Stored p q s) (site : q.code[pc]? = some (.step op y n))
    (ran : runOp policy s m op = .ok out) : StoredAt p q params (if out.ok then y else n) out.slots := by
  have unit : ∀ j src, op = .lendOctets j src → stride p q j = 1 := by
    rintro j src rfl
    exact beq_iff_eq.mp (plan.step site true).2.1
  have all := raw (state.all width typed) own (OctetLifetime.active_nodup ..) inv unit (life.edge site out.ok) ran
  exact Knows.widen (fun i _ => all i) (plan.step site out.ok).2.2

end Vive.Core.Reference.ByteOrigin
