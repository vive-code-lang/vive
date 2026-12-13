-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.LoanSplitProof
import Vive.Core.Reference.Interleaving.Activations

namespace Vive.Core.Reference.Interleaving.Hosted

/-- A repeated shared input may enter the physical frame in an
    additional local. It must stay bound to its original descriptor. -/
def incomingSlot? (p : Checked) (q : CheckedProc) (slot : Nat) : Option Nat :=
  if Schedule.descriptor q slot then some slot else
    let n := q.decl.args.length
    if slot < n then none else
      match q.decl.locals[slot-n]?.bind (·.byteSource) with
      | some (.input src) => if Schedule.descriptor q src && q.code.all (Schedule.preserves p q.decl slot) then some src else none
      | _ => none

private theorem saved_entry (stack : Provider.SavedPath p policy (Supply p) root (entrySlots root args) child s ks) :
    ∃ actual, s = entrySlots child actual := by
  cases stack <;> exact ⟨_,rfl⟩

def IncomingSlots (p : Checked) (q : CheckedProc) (s : Slots) :=
  ∀ slot src v, incomingSlot? p q slot = some src → s[slot]! = some (.byteView v) →
    Schedule.descriptor q src ∧ s[src]! = some (.byteView v)

theorem Live.incoming (here : Live source p names policy root args a)
    (safe : Control p names mode) (stable : views p names) : IncomingSlots p a.frame.proc a.frame.slots := by
  intro slot src v chosen value
  unfold incomingSlot? at chosen
  split at chosen
  · cases chosen; exact ⟨by assumption,value⟩
  dsimp only at chosen
  split at chosen
  · contradiction
  split at chosen
  · rename_i copied origin
    split at chosen <;> try contradiction
    rename_i held
    cases chosen
    obtain ⟨source,ok⟩ := Bool.and_eq_true_iff.mp held
    obtain ⟨initial,stack,steps⟩ := here.history
    obtain ⟨actual,rfl⟩ := saved_entry stack
    have len : actual.size = a.frame.proc.decl.args.length := by
      have size := (Provider.History.frame_size steps).symm.trans here.site.typed.1
      simpa [entrySlots,Proc.slots] using size
    have local_ := Path.keeps steps safe stable here.site.known (i := slot) fun site => by
      obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp site
      exact Array.all_eq_true.mp ok _ inside
    rw [CallInventory.value_eq_join,local_,entrySlots_local (by omega),len] at value
    cases key : a.frame.proc.decl.locals[slot-a.frame.proc.decl.args.length]? <;> simp [key] at origin
    rw [key] at value
    change initialLocal actual _ = some (.byteView v) at value
    simp only [initialLocal,origin,Option.bind,initialView] at value
    split at value <;> try contradiction
    rename_i parent seen
    cases value
    have bound := Ownership.inFrame ((CallInventory.value_eq_join actual _).trans seen)
    refine ⟨source,?_⟩
    rw [CallInventory.value_eq_join,Path.descriptor steps safe stable here.site.known source,entrySlots_arg bound,seen]
  · contradiction

/-- The result annotation proposes a source. LoanSplit verifies every
    path to success and the final publication to this actual. -/
def windowSource? (p : Checked) (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) (slot size : Nat) :=
  let dst := xs.idxOf slot
  let src? := (q.decl.args[dst]?.bind (·.exactRoot?)).bind fun name => q.decl.args.findIdx? (·.name == name)
  src?.filter fun src => src < xs.length && width p.records q.decl src == size && LoanSplit.lent q xs ws src slot

end Vive.Core.Reference.Interleaving.Hosted
