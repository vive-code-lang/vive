-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Operations
import Vive.Core.Reference.ObjectCodec.Parts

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
  · obtain ⟨_,_,_,_,_,_,_,_,release,_,wrote,_⟩ := recover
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
    (start : OctetLifetime.entering q before next j root) (kept : OctetLifetime.Same q before s t)
    (write : t = s.set! j (some (.byteView w))) (size : Within (OctetLifetime.physical q j w) (span p q j w))
    (at_ : Present t[i]! v) :
    Permitted (scope p q params next t) (if i = j then [.loan j] else roots r i) (span p q i v) := by
  obtain ⟨_,_,_,member,others⟩ := start
  have sub : ∀ i ∈ before, i ∈ next := by
    rw [others]; exact fun i h => (List.mem_filter.mp h).1
  subst t
  rcases at_.set with ⟨eq,value⟩ | ⟨other,was⟩
  · cases value.view
    subst i
    refine ⟨.loan j,by simp,member,_,?_,size⟩
    obtain ⟨_,read,_⟩ := at_
    have inside := Ownership.inFrame read
    simp [Array.set!_eq_setIfInBounds] at inside
    simp [Array.set!_eq_setIfInBounds,CallInventory.value_eq_join,inside]
  · rw [if_neg other]
    exact (old _ _ was).rebase (fun _ src => same_scope sub kept.slot src)

private theorem scalarNoView (ran : readObject (.scalar elem) bytes offset = some x) : ¬Contains x v := by
  rw [readObject.eq_def] at ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some.mp ran
  dsimp only at ran
  split at ran
  · cases ran; intro h; cases h
  · obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp ran
    cases done; intro h; cases h
  · obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp ran
    obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp next
    cases done
    unfold integerValue
    split <;> intro h <;> cases h

private theorem fieldView (found : Contains (.record xs) v) : ∃ x ∈ xs, Contains x v := by
  cases found with | field hit contains => exact ⟨_,hit,contains⟩

open ObjectCodec in
private theorem decodedNoView (ran : readObject obj bytes offset = some x) : ¬Contains x v := by
  by_cases many : composite obj
  · rw [decode_parts many,Option.map_eq_some'] at ran
    obtain ⟨xs,rows,rfl⟩ := ran
    obtain ⟨len,each⟩ := unpacked.mp rows
    intro found
    obtain ⟨_,hit,contains⟩ := fieldView found
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hit
    have at_ := List.getElem_mem (l := (parts obj).zip xs) (n := i) (by simp [←len,hi])
    rw [List.getElem_zip] at at_
    obtain ⟨child,k,member⟩ : ∃ t k, ((t,k),xs[i]) ∈ (parts obj).zip xs := ⟨_,_,at_⟩
    exact decodedNoView (each _ _ _ member) contains
  · cases obj <;> try contradiction
    exact scalarNoView ran
termination_by sizeOf obj
decreasing_by exact ObjectCodec.smaller (List.of_mem_zip member).1

private theorem elementsRetired (ran : runOp policy s m (.object (.restore root j count elem edit)) = .ok out)
    (found : Present out.slots[i]! v) : Present s[i]! v := by
  obtain ⟨_,closed,_,update⟩ := ElementLoan.restored ran
  cases edit
  · rw [show out.slots = s from update] at found
    exact found
  · obtain ⟨_,_,_,decoded,wrote⟩ := update
    rw [wrote] at found
    split at decoded
    rotate_left
    · rw [decoded,(ElementLoan.readonly closed).1] at found
      exact found
    rcases found.set with ⟨_,item⟩|⟨_,prior⟩
    · cases count with
      | slice => contradiction
      | fixed _ _ | place _ => exact (decodedNoView decoded item.spec).elim
      | buffer obj =>
        obtain ⟨_,_,_,_,read,rfl⟩ := ElementLoan.buffer_restored decoded
        cases item.spec with
        | buffer hit contains =>
          exact (decodedNoView read (.field (by simpa using hit) contains)).elim
    · exact prior

private theorem retiring [Measure] (old : Every p q (scope p q params before s) (roots r) s)
    (others : next = before.filter (· != j)) (kept : OctetLifetime.Same q next s t)
    (prior : Present s[i]! v) :
    Permitted (scope p q params next t) ((roots r i).map (expire j)) (span p q i v) := by
  obtain ⟨x,position,origin⟩ := old _ _ prior
  exact ⟨expire j x,List.mem_map.mpr ⟨x,position,rfl⟩,expires origin others kept.slot⟩

theorem raw [Measure] (old : Every p q (scope p q params before s) (roots r) s)
    (shape : OctetLifetime.Holds q s before) (unique : before.Nodup)
    (inv : OctetLifetime.Inventory base m (OctetLifetime.locals q s before))
    (unit : ∀ j src, op = .lendOctets j src ∨ op = .host (.shareBytes j src) → stride p q j = 1)
    (scaled : ∀ j src n t, op = .object (.lend j src n t) → stride p q j ≤ (n.element t).layout.size)
    (edge : OctetLifetime.transfer p q before next op y n) (ran : runOp policy s m op = .ok out) :
    Every p q (scope p q params next out.slots) (fun i => after p q r out.ok i op) out.slots := by
  intro i view here
  dsimp only
  unfold after
  split
  · obtain ⟨issued,keeps⟩ := Bool.and_eq_true_iff.mp edge
    obtain ⟨kind,start⟩ := of_decide_eq_true issued
    obtain ⟨_,_,_,_,eq⟩ := OctetLifetime.issue ran
    refine lending old start (OctetLifetime.preserve keeps ran) (congrArg Effect.slots eq) ?_ here
    simp only [OctetLifetime.physical,kind,Option.elim_none,span,unit _ _ (.inl rfl),extent_one]
    exact .refl _
  · obtain ⟨issued,keeps⟩ := Bool.and_eq_true_iff.mp edge
    obtain ⟨kind,start⟩ := of_decide_eq_true issued
    obtain ⟨_,_,_,_,_,eq⟩ := ElementLoan.lent ran
    refine lending old start (OctetLifetime.preserve keeps ran) (congrArg Effect.slots eq) ?_ here
    rw [span,extent_scale]
    refine ⟨rfl,Nat.le_refl _,?_⟩
    simp only [OctetLifetime.physical,kind,Option.elim_some,Interleaving.Objects.scale,Nat.zero_add]
    exact Nat.mul_le_mul_left _ (scaled _ _ _ _ rfl)
  · obtain ⟨ending,keeps⟩ := Bool.and_eq_true_iff.mp edge
    obtain ⟨kind,src,_,member,others⟩ := of_decide_eq_true ending
    exact retiring old others (OctetLifetime.preserve keeps ran)
      (retired (OctetLifetime.recovered kind src shape unique member inv ran) here)
  · obtain ⟨ending,keeps⟩ := Bool.and_eq_true_iff.mp edge
    obtain ⟨_,_,_,_,others⟩ := of_decide_eq_true ending
    exact retiring old others (OctetLifetime.preserve keeps ran) (elementsRetired ran here)
  · contradiction
  · rename_i dst src
    obtain ⟨rfl,same⟩ := OctetLifetime.steady (op := .host (.shareBytes dst src)) rfl edge
    have slots := (OctetLifetime.preserve same ran).slot
    obtain ⟨value,_,_,read,rfl⟩ := FrameOccupancy.Composition.shared_issued ran
    rcases here.set with ⟨target,actual⟩|⟨other,prior⟩
    · cases actual.view
      subst i
      rw [if_pos rfl,span,unit _ _ (.inr rfl),extent_one]
      exact ⟨.held,by simp,value,_,read,.refl _⟩
    · rw [if_neg other]
      exact (old _ _ prior).rebase (fun _ x => same_scope (fun _ e => e) slots x)
  · rename_i notLend notArray notReturn notRestore _ _
    have stationary : OctetLifetime.staticStep op := by
      unfold OctetLifetime.staticStep
      split
      · exact (notLend _ _ rfl).elim
      · exact (notReturn _ _ _ rfl).elim
      · exact (notArray _ _ _ _ rfl).elim
      · exact (notRestore _ _ _ _ _ rfl).elim
      · rfl
    obtain ⟨rfl,same⟩ := OctetLifetime.steady stationary edge
    have slots := (OctetLifetime.preserve same ran).slot
    have acquired := transported (q := q) old (fun _ test => paths test ran) here
    exact acquired.rebase (fun _ src => same_scope (fun _ e => e) slots src)

theorem StoredAt.primitive [Measure] (state : StoredAt p q params pc s) (plan : Body p q) (life : OctetLifetime.Body p q)
    (own : OctetLifetime.Holds q s (OctetLifetime.active q pc))
    (inv : OctetLifetime.Inventory base m (OctetLifetime.locals q s (OctetLifetime.active q pc)))
    (width : s.size = q.decl.slots.length) (typed : Stored p q s) (site : q.code[pc]? = some (.step op y n))
    (ran : runOp policy s m op = .ok out) : StoredAt p q params (if out.ok then y else n) out.slots := by
  have unit : ∀ j src, op = .lendOctets j src ∨ op = .host (.shareBytes j src) → stride p q j = 1 := by
    rintro j src (rfl | rfl) <;> exact beq_iff_eq.mp (plan.step site true).2.1
  have scaled : ∀ j src n t, op = .object (.lend j src n t) → stride p q j ≤ (n.element t).layout.size := by
    rintro j src n t rfl
    exact of_decide_eq_true (plan.step site true).2.1
  have all := raw (state.all width typed) own (OctetLifetime.active_nodup ..) inv unit scaled (life.edge site out.ok) ran
  exact Knows.widen (fun i _ => all i) (plan.step site out.ok).2.2

end Vive.Core.Reference.ByteOrigin
