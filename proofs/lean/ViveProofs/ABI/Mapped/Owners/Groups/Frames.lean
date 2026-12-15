-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Owners.Groups.Checker
import ViveProofs.ABI.Mapped.Owners.Frame
import ViveProofs.ABI.Mapped.Bodies.Stack
import Vive.Core.ReferenceHistory
import ViveProofs.ABI.Mapped.Owners.Groups.Funding

/-! A suspended caller retains its borrowed-memory representation
while a nested call changes the owner ledger. Owners and their
initialized contents travel with their C implementation slots. -/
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

structure Current (g : Group u key) (space : Space) (policy : RunPolicy) (w : Context) (pc : Nat)
    (s : Slots) (ks : List Continuation) (m : Memory) (cells : Cells) (cs : List Body.Saved) (book : Ledger) : Prop where
  valid : Valid u g.keys w (Handles u.graph)
  active : w.active pc
  size : s.size = w.proc.decl.slots.length
  path : Path w policy pc s
  held : Holds u.schema space m (w.row pc) cells s
  parents : Stack g space m policy w cells ks cs
  paired : Paired book m
  funds : Reference.Ownership.Asset.capacity.frame s ≤ m.held
  history : ∃ start, History u.graph policy w.proc start pc s

def Aligned (g : Group u key) (space : Space) (policy : RunPolicy) (start : Memory)
    (src : Next) (actual : Vive.C.Mapped.Owners.State) :=
  ∃ m, ABI.Mapped.Bodies.Related g space m policy src actual.1 ∧ Paired actual.2 m ∧ m.regions = start.regions

def Progress (g : Group u key) (space : Space) (policy : RunPolicy) (alloc : Allocator) (w : Context) (pc : Nat)
    (s : Slots) (ks : List Continuation) (m : Memory) (cells : Cells) (cs : List Body.Saved) (l : Ledger) :=
  ∃ next, Reference.Machine.advance u.graph policy ⟨w.proc,pc,s⟩ ks m = .ok next ∧
    Aligned g space policy m next (step alloc space u.unit w.worker ⟨Vive.C.label pc,cells⟩ cs l)

theorem restore (parents : Stack g space mem policy w cells ks cs) (same : other.regions = mem.regions) :
    Stack g space other policy w cells ks cs := by
  induction parents with
  | nil => exact .nil
  | push ok size saved link site child read path pinned _ ih =>
    exact .push ok size (transport saved same) link site child read path pinned ih

theorem kept (fetch : w.worker.fetch label = some (.owner op)) :
    Body.Same w.worker cells (Body.put cells op.destination v) := by
  intro i fixed
  have ne : i ≠ op.destination := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Body.preserved fetch fixed)).1
  simp [Body.put,ne]

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

theorem retained (ready : (d,.fullOwner) ∈ w.row pc) :
    ∃ id words, cells d = some (.owner ⟨some id,words.map some⟩) ∧ liveAt slots d = .ok (.owner id words) ∧
      words.size.toUInt64.toNat = words.size := by
  obtain ⟨_,_,phys,logical,rep⟩ := Holds.get c.held ready
  cases rep with | fullOwner fit => exact ⟨_,_,phys,logical,fit⟩

theorem advance (site : w.proc.code[pc]? = some (.step op y n))
    (logical : runOp policy slots mem op = .ok ⟨ok,next,final⟩) (target : (if ok then y else n) = dst)
    (native : step alloc space u.unit w.worker ⟨Vive.C.label pc,cells⟩ cs l = atLabel w dst after_ book cs)
    (active : w.active dst) (size : next.size = slots.size) (same : Body.Same w.worker cells after_)
    (held : Holds u.schema space final (w.row dst) after_ next)
    (regions : final.regions = mem.regions) (paired : Paired book final) :
    Progress g space policy alloc w pc slots ks mem cells cs l := by
  obtain ⟨ran,path⟩ := Bodies.ordinary (p := u.graph) (stack := ks) site logical
  rw [target] at ran path
  refine ⟨_,ran,?_⟩
  rw [native]
  exact ⟨final,.running c.valid (size.trans c.size) (c.path.next path) (.atLabel active held)
    (restore (c.parents.update same) regions),paired,regions⟩

end ViveProofs.ABI.Mapped.Owners.Groups
