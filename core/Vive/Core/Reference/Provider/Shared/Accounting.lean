-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Shared.Amounts
import Vive.Core.Reference.Provider.Shared.Schedule

namespace Vive.Core.Reference.Provider.Shared
open Interleaving FrameOccupancy Ownership

/-- Besides the exchanged descriptor, a provider can retain incoming
    positions and transfer values with no tracked resources. -/
def Eligible (records : List Record) (d : Proc) : Prop :=
  ∀ i : Fin d.args.length,
    neutral records d d.args[i] ∨
    (port? d).map (·.position) = some i.val

instance (records : List Record) (d : Proc) : Decidable (Eligible records d) := by
  let slots := d.args.toArray
  have arg (i : Fin d.args.length) : d.args[i] = slots[i.val]'(by simp [slots]) := by simp [slots]
  unfold Eligible
  simp only [arg]
  infer_instance

def covered (p : Checked) :=
  p.procs.all fun q => q.decl.nativeLeaf.isNone || decide (Eligible p.records q.decl)

private theorem stable {worker : Scheduler.Activation} {r : Hosted.Request p worker} (observation : Hosted.Receipt driver r m host out final)
    (ok : Eligible p.records r.callee.decl) (a : Asset) (j : Nat) (bound : j < r.actual.size)
    (other : out.ok = false ∨ (port? r.callee.decl).map (·.position) ≠ some j) :
    a.slot r.actual[j]! = a.slot out.slots[j]! := by
  obtain ⟨stage,written,same⟩ := observation.contract.frame
  have inside : j < r.callee.decl.args.length := r.typed.arity ▸ bound
  let s := r.callee.decl.args[j]
  have formal : r.callee.decl.args[j]? = some s := getElem?_pos r.callee.decl.args j inside
  have present : r.actual[j]!.isSome = s.live := by
    simpa only [CallInventory.value_eq_join] using r.typed.present _ _ formal
  rcases ok ⟨j,inside⟩ with unchanged | moved
  · exact observation.contract.neutral_slot r.typed formal unchanged a
  · have fail := other.resolve_right (fun away => away moved)
    obtain ⟨port,_,pos⟩ := Option.map_eq_some.mp moved
    have eq : port.buffer = s := Option.some.inj (port.formal.symm.trans (pos ▸ formal))
    have ty := eq ▸ port.typed
    have check := Foreign.transfers r.checked (List.mem_of_getElem? formal)
    rw [same,fail,(buffer formal ty check present).1]

/-- The asset exchange of one actual typed reply. -/
theorem exchanged {bank : σ → Bank} {worker : Scheduler.Activation} {r : Hosted.Request p worker} (profile : covered p = true)
    (h : Hosted.Receipt driver r m host out next)
    (behavior : accepts r.callee.decl r.actual out (bank host) (bank next)) (a : Asset) :
    bond bank host a + a.frame r.actual = bond bank next a + a.frame out.slots := by
  have selected := List.mem_of_find?_eq_some (resolved r.found)
  have ok := List.all_eq_true.mp profile _ selected
  simp only [r.native,Option.isNone_some,Bool.false_or,decide_eq_true_eq] at ok
  have size : r.actual.size = out.slots.size := by
    obtain ⟨_,_,staged⟩ := h.contract.frame
    simp [r.typed.arity,staged,commit]
  have unchanged (same : bank next = bank host)
      (kept : ∀ j < r.actual.size, a.slot r.actual[j]! = a.slot out.slots[j]!) :
      bond bank host a + a.frame r.actual = bond bank next a + a.frame out.slots := by
    rw [equal_frames a size kept]; unfold bond; rw [same]
  unfold accepts at behavior
  cases result : out.ok
  · simp only [result,Bool.false_eq_true,if_false] at behavior
    exact unchanged behavior fun j bound => stable h ok a j bound (.inl result)
  simp only [result,if_true] at behavior
  cases choice : port? r.callee.decl with
  | none =>
    rw [choice] at behavior
    exact unchanged behavior fun j bound => stable h ok a j bound (.inr (by simp [choice]))
  | some port =>
    rw [choice] at behavior
    obtain ⟨key,_,move⟩ := behavior
    have credit := Posting.account move a
    have inside : port.position < r.actual.size := by
      rw [r.typed.arity]; exact (List.getElem?_eq_some_iff.mp port.formal).1
    have debit := one_formal a size inside (fun j bound different =>
      stable h ok a j bound (.inr (by simp [choice,Ne.symm different])))
    simp only [Port.post] at credit
    omega

/-- The scheduler's full ownership balance follows from the bank's
    four local transitions. It does not have to be assumed separately
    for each opaque family, owner and allocation capacity. -/
theorem accounted (profile : covered p = true) (law : Law p driver bank) :
    Hosted.Accounted driver p (bond bank) := by
  constructor
  · intro worker r m host next waiting
    funext a
    unfold bond
    rw [law.wait _ _ _ _ _ waiting]
  · intro worker r m host out next h a
    exact exchanged profile h (law.transfer _ _ _ _ _ _ r.typed h.reply) a

end Vive.Core.Reference.Provider.Shared
