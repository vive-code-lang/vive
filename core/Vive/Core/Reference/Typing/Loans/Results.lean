-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Lenders

/-! Returned descriptors have a concrete ancestor among the input
    loans named by their formal. Alternatives denote a choice. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing

def SuppliedBy (d : Proc) (inputs : Slots) (dst : Slot) (v : Value) :=
  ∃ j, Lender d dst j ∧ inputs[j]! = some v

def ReturnsFrom (d : Proc) (inputs : Slots) (ok : Bool) (out : Slots) :=
  ∀ {i : Nat} {dst : Slot}, d.args[i]? = some dst → readType dst.ty → dst.origins.isSome →
    d.liveOnExit ok dst → ∀ value, out[i]! = some value → Projected (SuppliedBy d inputs dst) value

theorem declared {g : Env} (hit : (g.withProc d).slot i = dst) (named : dst.origins.isSome) :
    ∃ src, (g.withProc d).roots i = some src := by
  apply Option.isSome_iff_exists.mp
  simpa [Env.roots,origins,hit] using named

theorem result_state {i : Nat} {g : Env} {d : Proc} (ret : Returns (g.withProc d) f ok)
    (hit : d.args[i]? = some dst) (kind : dst.ty.isWindow = false) (active : d.liveOnExit ok dst)
    (name : (g.withProc d).roots i = some src) : f[i]? = some (.loan src) := by
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  have at_ : (dst,i) ∈ (g.withProc d).slots.toList.zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    simpa only [Env.withProc,List.toList_toArray,Proc.slots,List.getElem?_append_left inside] using hit
  have status := ret (dst,i) at_
  simp only [Env.withProc,inside,↓reduceIte] at status
  obtain eq | ⟨bad,_⟩ := status.2 active _ (Option.mem_toList.mpr name)
  · exact eq
  rw [kind] at bad
  contradiction

theorem result_parents {i : Nat} {g : Env} {d : Proc} (ret : Returns (g.withProc d) f ok)
    (hit : d.args[i]? = some dst) (kind : readType dst.ty) (active : d.liveOnExit ok dst)
    (name : (g.withProc d).roots i = some src) : parents f i = src.roots := by
  simp [parents,result_state ret hit (read_window kind) active name,SlotState.parents]

theorem roots_nonempty (src : Roots) : src.roots ≠ [] := by cases src <;> simp [LoanOrigin.roots]

theorem Links.returned {g : Env} {d : Proc} (links : Links (g.withProc d) f slots)
    (sig : Signature (g.withProc d)) (ret : Returns (g.withProc d) f ok)
    (kept : Same d inputs slots) : ReturnsFrom d inputs ok slots := by
  intro i dst hit kind named active value held
  have slot := argument_slot (g:=g) hit
  have read : readType ((g.withProc d).ty i) := by simpa [Env.ty,slot] using kind
  obtain ⟨src,root⟩ := declared slot named
  have parents_ := result_parents ret hit kind active root
  apply links i read (parents_.symm ▸ roots_nonempty src) value held
  intro j mem
  rw [parents_] at mem
  have source := lender sig read root mem
  rw [slot] at source
  refine ⟨read_loan (source.kind (g:=g)),fun _ v present => .inl ⟨j,source,?_⟩⟩
  simpa only [CallInventory.value_eq_join,kept j source.original] using present

theorem ReturnsFrom.entry {q : CheckedProc} {inputs : Slots} (returned : ReturnsFrom q.decl (entrySlots q inputs) ok out)
    (arity : inputs.size = q.decl.args.length) : ReturnsFrom q.decl inputs ok out := by
  intro i dst hit kind named active value held
  obtain ⟨parent,⟨j,source,old⟩,path⟩ := returned hit kind named active value held
  have bound : j < inputs.size := by
    obtain ⟨_,arg,_⟩ := source
    exact arity.symm ▸ (List.getElem?_eq_some_iff.mp arg).1
  refine ⟨parent,⟨j,source,?_⟩,path⟩
  simpa only [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_left bound] using old

end Vive.Core.Reference.Typed.Loans
