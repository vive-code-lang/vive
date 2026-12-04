-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Groups.Frames
import Vive.Core.Reference.Library.WordVector.Model

/-! An initialized physical vector and its current logical contents
are received from the same typed worker slot. -/
namespace ViveProofs.ABI.Mapped.Vectors

open Vive.Core Reference Reference.Machine
open Native.MappedC.Bodies (Context Inventory Key Row emit erase hasWord)
open Native.MappedC.Vectors (Rule gives)
open Native.MappedC.Owners.Groups (Group)
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Ledger Allocator)
open Vive.C.Mapped.Vectors (Dense Library provider account)
open Vive.C.Resources (Storage)
open Vive.C.Resources.Growth (plan vacant)
open ViveProofs.ABI.Mapped.Owners (Paired Needed step atLabel transport)
open ViveProofs.ABI.Mapped.Owners.Groups (Current Progress kept advance)
open Bodies (Rep Holds)

variable {u : Inventory} {key : Key} {g : Group u key} {w : Context}
variable {space : Space} {policy : RunPolicy} {alloc : Allocator} {pc : Nat}
variable {slots : Slots} {mem : Memory} {cells : Cells} {l : Ledger}
variable {ks : List Continuation} {cs : List Vive.C.Mapped.Body.Saved}

abbrev Action := Vive.C.Mapped.Vectors.Operation
abbrev Progresses (_c : Current g space policy w pc slots ks mem cells cs l) (alloc : Allocator) :=
  Progress g space policy alloc w pc slots ks mem cells cs l

def words (b : Dense) : Reference.Library.WordVector.Buffer := ⟨b.storage.capacity,b.values⟩
abbrev logical (b : Dense) := (words b).owner

theorem represented {b : Dense} (ok : b.Valid) :
    Rep schema space mem .vector (some (.vector b)) (some (logical b)) := .vector ok

structure Received (cells : Cells) (slots : Slots) (i : Nat) (b : Dense) : Prop where
  found : Vive.C.Mapped.Vectors.fetch cells i = some b
  live : liveAt slots i = .ok (logical b)
  valid : b.Valid

theorem Received.read (h : Received cells slots i b) :
    readBuffer slots i = .ok (b.storage.capacity,b.values.map Value.word) := by
  rw [readBuffer,h.live]
  rfl

theorem receive (c : Current g space policy w pc slots ks mem cells cs l) (live : (i,.vector) ∈ w.row pc) :
    ∃ b, Received cells slots i b := by
  obtain ⟨_,_,actual,seen,rep⟩ := Holds.get c.held live
  cases rep with
  | vector fit => exact ⟨_,by simp [Vive.C.Mapped.Vectors.fetch,actual],seen,fit⟩

theorem removed (h : Holds schema space mem row cells slots) (dst : Nat) (value : Vive.C.Mapped.Body.Datum) :
    Holds schema space mem (erase row dst) (Vive.C.Mapped.Body.put cells dst value) (slots.set! dst none) := by
  intro i ty got
  have ne : i ≠ dst := bne_iff_ne.mp (List.mem_filter.mp got).2
  rw [Vive.C.Mapped.Body.put,if_neg (by simpa using ne)]
  exact Holds.lost h none got

abbrev At (w : Context) (pc : Nat) (op : Action) :=
  w.worker.fetch (Vive.C.label pc) = some (.owner (.vector op))

theorem second (read : At w pc op) (extra : (Vive.C.Mapped.Owners.Operation.vector op).second = some d)
    (v : Vive.C.Mapped.Body.Datum) :
    Vive.C.Mapped.Body.Same w.worker cells (Vive.C.Mapped.Body.put cells d v) := by
  intro j fixed
  have kept := (Bool.and_eq_true_iff.mp (Vive.C.Mapped.Body.preserved read fixed)).2
  have ne : j ≠ d := by simpa [extra] using kept
  simp [Vive.C.Mapped.Body.put,ne]

theorem ran (read : At w pc op) (take : op.execute .specified alloc l cells = some (⟨Vive.C.label dst,after_⟩,book)) :
    step alloc space defs w.worker ⟨Vive.C.label pc,cells⟩ cs l = atLabel w dst after_ book cs :=
  Owners.movedOwner read take

theorem next (c : Current g space policy w pc slots ks mem cells cs l) (read : At w pc op)
    (site : w.proc.code[pc]? = some (.step instr y n))
    (ref_ : runOp policy slots mem instr = .ok ⟨bit,slots',mem'⟩) (target : (if bit then y else n) = dst)
    (actual : op.execute .specified alloc l cells = some (⟨Vive.C.label dst,after_⟩,book))
    (edge : w.next dst supply) (size : slots'.size = slots.size) (stable : Vive.C.Mapped.Body.Same w.worker cells after_)
    (provided : Holds u.schema space mem supply after_ slots')
    (regions : mem'.regions = mem.regions) (paired : Paired book mem') : Progresses c alloc :=
  advance (dst := dst) c site ref_ target (ran read actual) edge.1 size stable
    (transport (Holds.restrict provided edge.2) regions) regions paired

theorem refusal (c : Current g space policy w pc slots ks mem cells cs l) (read : At w pc op)
    (site : w.proc.code[pc]? = some (.step instr y n))
    (ref_ : runOp policy slots mem instr = .ok ⟨false,slots,mem⟩)
    (actual : op.execute .specified alloc l cells = some (⟨Vive.C.label n,cells⟩,l))
    (edge : w.next n (w.row pc)) : Progresses c alloc :=
  next (dst := n) c read site ref_ rfl actual edge rfl (Vive.C.Mapped.Body.Same.refl w.worker cells) c.held rfl c.paired

end ViveProofs.ABI.Mapped.Vectors
