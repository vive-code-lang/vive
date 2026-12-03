-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Groups.Frames
import Vive.Core.Difference.Reference

/-! An omitted owner test has a source path proof. If the offset
is out of range, both procedures must retain an explicit refusal
edge and the frame that reaches it. -/
namespace ViveProofs.ABI.Mapped.Owners.Groups

open Vive.Core Native.MappedC
open Native.MappedC.Bodies (Context Inventory Key Row Valid inputs results emit erase hasWord)
open Native.MappedC.Owners.Groups
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Operation Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep Stack Path)

variable {u : Inventory} {key : Key} {g : Group u key} {w : Context}
variable {space : Space} {policy : RunPolicy} {alloc : Allocator} {pc : Nat}
variable {slots : Slots} {mem : Memory} {cells : Cells} {l : Ledger}
variable {ks : List Continuation} {cs : List Body.Saved}

private theorem length (data : liveAt slots src = .ok (.owner ident words)) :
    Optimizer.Elision.extent slots src = words.size := by
  have raw : slots[src]?.bind id = some (.owner ident words) := by
    cases eq : slots[src]?.bind id <;> simp [liveAt,eq] at data
    simp [data]
  simp [raw,Optimizer.Elision.extent,Loops.Incoming.length,readLength,data,bind,Except.bind,pure,Except.pure,Except.toOption]

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

theorem missed (fail : failure u.graph w pc src idx n fall)
    (site : w.proc.code[pc]?.bind Optimizer.Access.atInstr = some ⟨.words,src,idx,1⟩)
    (data : liveAt slots src = .ok (.owner ident words)) (pos : readArg slots idx = .ok i)
    (bad : ¬i.toNat < words.size) : fall = some (Vive.C.label n) ∧ w.next n (w.row pc) := by
  cases fall with
  | some _ => exact ⟨congrArg some fail.1,fail.2⟩
  | none =>
    obtain ⟨start,path⟩ := c.history
    rcases fail with passes | gap
    · obtain ⟨cert,ok⟩ := (localSites u.graph w pc).checked pc _ passes site
      have valid : ReturnBounds.InputEvidence u.graph {} := ⟨by simp⟩
      have shape : w.proc.decl.slots.length ≤ start.size := by rw [←path.frame_size,c.size]; exact Nat.le_refl _
      have bound := cert.access (Optimizer.Elision.Frames.valid valid) path shape ok pos (length data)
      change i.toNat+1 ≤ words.size at bound
      omega
    · let proof := GapPlan.planAccesses w.proc
      have seen : readWords slots src = .ok words.toSubarray := by simp [readWords,data,bind,Except.bind,pure,Except.pure]
      apply False.elim
      apply bad
      cases idx with
      | reg j => simpa [Array.toSubarray,Subarray.size] using proof.words_fit path gap seen pos
      | lit val =>
        cases pos
        have bound := proof.gap_sound path (show proof.proveGap pc (.extent src) .zero (i.toNat+1) from gap)
        simpa [GapPlan.values,GapPlan.extent,readLength,data,bind,Except.bind,pure,Except.pure,Except.toOption] using bound

theorem decline (site : w.proc.code[pc]? = some (.step op y n)) (no : w.next n (w.row pc))
    (fetch : w.worker.fetch (Vive.C.label pc) = some (.owner native))
    (logical : runOp policy slots mem op = .ok ⟨false,slots,mem⟩)
    (actual : native.execute .specified alloc l cells = some (⟨Vive.C.label n,cells⟩,l)) :
    Progress g space policy alloc w pc slots ks mem cells cs l :=
  advance (dst := n) c site logical rfl (movedOwner fetch actual) no.1 rfl (.refl _ _) (Holds.restrict c.held no.2) rfl c.paired

theorem replace (site : w.proc.code[pc]? = some (.step op y n)) (dest : gives w pc d y ty)
    (fetch : w.worker.fetch (Vive.C.label pc) = some (.owner native)) (writes : native.destination = d)
    (logical : runOp policy slots mem op = .ok ⟨true,slots.set! d (some val),mem⟩)
    (actual : native.execute .specified alloc l cells = some (⟨Vive.C.label y,Body.put cells d data⟩,l))
    (rep : Rep u.schema space mem ty (some data) (some val)) :
    Progress g space policy alloc w pc slots ks mem cells cs l := by
  have inside : d < slots.size := c.size ▸ dest.1.1
  subst d
  exact advance (dst := y) c site logical rfl (movedOwner fetch actual) dest.2.1 (by simp) (kept fetch)
    (Holds.restrict (Holds.overwrite c.held inside rep) dest.2.2) rfl c.paired

end ViveProofs.ABI.Mapped.Owners.Groups
