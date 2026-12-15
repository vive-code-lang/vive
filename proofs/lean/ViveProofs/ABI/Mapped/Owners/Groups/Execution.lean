-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Groups.Transitions
import ViveProofs.ABI.Mapped.Owners.Execution

/-! At every instruction budget a managed group either runs
out of fuel or returns the same public cells and ledger. The
source executes its nested frames and the C machine uses the
actual callee selected in the translation unit. -/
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

open Vive.C.Mapped.Owners (State)
variable {base : Memory}

def Status (g : Group u key) (space : Space) (base : Memory) (source : Result (Stop × Memory)) : State → Prop
  | (.undefined,_) | (.trapped,_) => False
  | (.running ..,_) => source = .error "value execution exhausted its instruction fuel"
  | (.returned b cells,l) => ∃ slots final, source = .ok (.returned b slots,final) ∧
      Holds u.schema space final (results g.root.proc b) cells slots ∧ Paired l final ∧ final.regions = base.regions

private theorem carried (start : next.regions = base.regions) (h : Aligned g space policy next src dst) :
    Aligned g space policy base src dst := by
  obtain ⟨m,f,pair_,regions⟩ := h
  exact ⟨m,f,pair_,regions.trans start⟩

theorem walk (paid : Funded u.graph policy src) (history : Reference.validNext u.graph policy g.root.proc begin_ src) (link : Aligned g space policy base src actual) (sync : Compatible policy alloc space u.unit fuel actual) :
    Status g space base (resume u.graph policy fuel src)
      (Vive.C.Mapped.Owners.run .specified alloc .specified space u.unit fuel actual) := by
  induction fuel generalizing src actual with
  | zero =>
    obtain ⟨val,l⟩ := actual
    obtain ⟨m,paired,same,regions⟩ := link
    change ABI.Mapped.Bodies.Related g space m policy src val at paired
    cases paired with
    | running => rfl
    | returned held => exact ⟨_,_,rfl,held,same,regions⟩
  | succ n ih =>
    obtain ⟨val,l⟩ := actual
    obtain ⟨m,paired,same,regions⟩ := link
    change ABI.Mapped.Bodies.Related g space m policy src val at paired
    cases paired with
    | returned held => exact ⟨_,_,rfl,held,same,regions⟩
    | @running w pc slots cells ks cs valid size path point parents =>
      obtain ⟨start,_,visited⟩ := history
      obtain ⟨next,ran,matched⟩ : Progress g space policy alloc w pc slots ks m cells cs l := by
        rcases Bodies.positioned valid size path point parents with ⟨active,held⟩ | ⟨next,took,linked⟩
        · exact progress ⟨valid,active,size,path,held,parents,same,paid.current,⟨start,visited⟩⟩ sync.1
        · exact ⟨next,took,regularStep same linked⟩
      rw [resume_eq ran]
      exact ih (paid.advance ran) (Reference.advance_valid ⟨start,by assumption,visited⟩ ran) (carried regions matched) sync.2

theorem agreement (g : Group u key) (funded : Funded u.graph policy (.next (Reference.Machine.frame g.root.proc args) [] base))
    (empty : Paired {} base) (size : args.size = g.root.proc.decl.args.length)
    (entry : Holds u.schema space base (inputs g.root.proc) cells (entrySlots g.root.proc args))
    (sync : Compatible policy alloc space u.unit fuel (Body.start u.unit key.2 cells,{})) :
    Status g space base (exec u.graph policy fuel (Reference.Machine.frame g.root.proc args) [] base)
      (Vive.C.Mapped.Owners.run .specified alloc .specified space u.unit fuel (Body.start u.unit key.2 cells,{})) :=
  walk funded ⟨_,.root,.entry⟩ ⟨base,Bodies.initial g size entry,empty,rfl⟩ sync

end ViveProofs.ABI.Mapped.Owners.Groups
