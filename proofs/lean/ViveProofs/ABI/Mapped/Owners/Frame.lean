-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Accounting
import ViveProofs.ABI.Mapped.Bodies.Local

/-! The two active worker frames have the same initialized values and
allocator ledger. A remembered store links its native array element
to the exact operand used for a forwarded load. -/
namespace ViveProofs.ABI.Mapped.Owners

open Vive.Core Native.MappedC.Bodies Native.MappedC.Owners
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Flavor Buffer Data Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep)

open ABI.Mapped.Bodies (Path)
open Native.MappedC (Schema)
variable {schema : Schema} {space : Space} {base mem : Memory} {slots : Slots} {cells : Cells}
variable {w : Context} {tbl : Table} {policy : RunPolicy} {alloc : Allocator} {l : Ledger}

def Echo (cells : Cells) : Option LastWrite → Prop
  | none => True
  | some e => ∃ b v, Vive.C.Mapped.Owners.buffer cells e.owner = some b ∧
    b.data[e.index.toNat]? = some (some v) ∧ Body.value cells e.value = some (.word v)

def Needed (policy : RunPolicy) (alloc : Allocator) (l : Ledger) (s : Cells) : Option Block → Prop
  | some (.owner (.vector (.shrink i size ..))) => ∀ b n, Vive.C.Mapped.Vectors.fetch s i = some b →
      Body.word s size = some n → let target := Vive.C.Resources.Contraction.target b.storage n
      target < b.storage.capacity → Agrees policy alloc l .reallocate target.toUInt64
  | some (.owner (.vector (.reserve i size ..))) => ∀ b n, Vive.C.Mapped.Vectors.fetch s i = some b →
      Body.word s size = some n → Extends policy alloc l b.storage.capacity n
  | some (.owner (.vector (.init _ size ..))) => ∀ n, Body.word s size = some n →
      Agrees policy alloc l .reallocate n
  | some (.owner (.allocate mode _ size ..)) => ∀ n, Body.word s size = some n →
      Agrees policy alloc l mode.flavor n
  | some (.owner (.fromWords _ xs ..)) => Agrees policy alloc l .copy xs.length.toUInt64
  | _ => True

def step (alloc : Allocator) (space : Space) (defs : Body.Unit) :=
  Vive.C.Mapped.Owners.step .specified alloc .specified space defs

def Compatible (policy : RunPolicy) (alloc : Allocator) (space : Space) (defs : Body.Unit) :
    Nat → Vive.C.Mapped.Owners.State → Prop
  | n+1,(.running w pt stack,l) =>
    Needed policy alloc l pt.cells (w.fetch pt.label) ∧
      Compatible policy alloc space defs n (step alloc space defs w pt stack l)
  | _,_ => True

theorem controlled (fits : Realizable policy) : Compatible policy (policyAllocator policy) space defs fuel state := by
  induction fuel generalizing state with
  | zero => trivial
  | succ n ih =>
    obtain ⟨state,l⟩ := state
    cases state <;> try trivial
    refine ⟨?_,ih⟩
    unfold Needed
    split
    · exact fun _ _ _ _ _ => policy_agrees fits
    · exact fun _ _ _ _ => policy_extends fits
    · exact fun _ _ => policy_agrees fits
    · exact fun _ _ => policy_agrees fits
    · exact policy_agrees fits
    · trivial

structure Current (schema : Schema) (w : Context) (tbl : Table) (space : Space) (base : Memory)
    (policy : RunPolicy) (pc : Nat) (slots : Slots) (mem : Memory) (cells : Cells) (ledger : Ledger) : Prop where
  active : w.active pc
  size : slots.size = w.proc.decl.slots.length
  path : Path w policy pc slots
  held : Holds schema space mem (w.row pc) cells slots
  regions : mem.regions = base.regions
  paired : Paired ledger mem
  balance : Balance tbl pc ledger
  echo : Echo cells (last tbl pc)

structure Finished (schema : Schema) (w : Context) (space : Space) (base : Memory) (ok : Bool)
    (slots : Slots) (mem : Memory) (cells : Cells) (l : Ledger) : Prop where
  held : Holds schema space mem (results w.proc ok) cells slots
  regions : mem.regions = base.regions
  paired : Paired l mem
  closed : Closed l

def atLabel (w : Context) (pc : Nat) (cells : Cells) (l : Ledger) (parents : List Body.Saved := []) : Vive.C.Mapped.Owners.State :=
  (.running w.worker ⟨Vive.C.label pc,cells⟩ parents,l)

inductive Related (schema : Schema) (w : Context) (tbl : Table) (space : Space) (base : Memory)
    (policy : RunPolicy) : Next → Vive.C.Mapped.Owners.State → Prop
  | active (ready : Current schema w tbl space base policy pc s m c b) :
      Related schema w tbl space base policy (.next ⟨w.proc,pc,s⟩ [] m) (atLabel w pc c b)
  | returned (done : Finished schema w space base ok s m c b) :
      Related schema w tbl space base policy (.stop (.returned ok s) m) (.returned ok c,b)

def Moves (schema : Schema) (w : Context) (tbl : Table) (space : Space) (base : Memory) (policy : RunPolicy)
    (alloc : Allocator) (graph : Checked) (defs : Body.Unit) (pc : Nat) (slots : Slots) (mem : Memory)
    (cells : Cells) (l : Ledger) :=
  ∃ next, advance graph policy ⟨w.proc,pc,slots⟩ [] mem = .ok next ∧
    Related schema w tbl space base policy next (step alloc space defs w.worker ⟨Vive.C.label pc,cells⟩ [] l)

theorem movedOwner (fetch : w.worker.fetch (Vive.C.label pc) = some (.owner op))
    (ran : Vive.C.Mapped.Owners.Operation.execute .specified alloc l cells op = some (⟨Vive.C.label dst,after_⟩,book)) :
    step alloc space defs w.worker ⟨Vive.C.label pc,cells⟩ parents l = atLabel w dst after_ book parents := by
  simp [step,Vive.C.Mapped.Owners.step,fetch,ran,atLabel]

theorem movedPlain (fetch : w.worker.fetch (Vive.C.label pc) = some block)
    (ran : block.execute space cells w.worker.vars = some ⟨Vive.C.label dst,after_⟩) :
    step alloc space defs w.worker ⟨Vive.C.label pc,cells⟩ parents l = atLabel w dst after_ l parents := by
  cases block <;> first | contradiction | simp [step,Vive.C.Mapped.Owners.step,fetch,Body.step,ran,atLabel]

theorem returned (fetch : w.worker.fetch (Vive.C.label pc) = some (.ret bit)) :
    step alloc space defs w.worker ⟨Vive.C.label pc,cells⟩ [] l = (.returned bit cells,l) := by
  simp [step,Vive.C.Mapped.Owners.step,fetch,Body.step,Body.finish]

theorem advance (c : Current schema w tbl space base policy pc slots mem cells l)
    (site : w.proc.code[pc]? = some (.step op y n))
    (raw : runOp policy slots mem op = .ok ⟨ok,next,final⟩) (target : (if ok then y else n) = dst)
    (physical : step alloc space defs w.worker ⟨Vive.C.label pc,cells⟩ [] l = atLabel w dst after_ book)
    (active : w.active dst) (size : next.size = slots.size)
    (held : Holds schema space final (w.row dst) after_ next)
    (region : final.regions = mem.regions) (paired : Paired book final) (counted : Balance tbl dst book)
    (echo : Echo after_ (last tbl dst)) :
    Moves schema w tbl space base policy alloc graph defs pc slots mem cells l := by
  obtain ⟨run_,path⟩ := Bodies.ordinary (p := graph) (stack := []) site raw
  rw [target] at run_ path
  refine ⟨_,run_,?_⟩
  rw [physical]
  exact .active ⟨active,size.trans c.size,c.path.next path,held,region.trans c.regions,paired,counted,echo⟩

end ViveProofs.ABI.Mapped.Owners
