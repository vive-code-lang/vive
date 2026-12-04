-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Store

/-! A directly read or forwarded value equals the initialized
logical owner word at the requested index. -/
namespace ViveProofs.ABI.Mapped.Owners

open Vive.Core Native.MappedC.Bodies Native.MappedC.Owners
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Flavor Buffer Data Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep)

theorem view (xs : Array UInt64) (i : Nat) (hit : xs[i]? = some v) : xs.toSubarray[i]? = some v := by
  obtain ⟨valid,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
  have bound : i < xs.toSubarray.size := by simpa [Array.toSubarray,Subarray.size] using valid
  rw [getElem?_pos xs.toSubarray i bound]
  change some (xs.toSubarray.get ⟨_,bound⟩) = _
  simp [Subarray.get,Array.toSubarray]

variable {schema : Native.MappedC.Schema} {space : Space} {base mem : Memory} {slots : Slots} {cells : Cells}
variable {w : Context} {tbl : Table} {policy : RunPolicy} {alloc : Allocator} {l : Ledger} {plan : Contents}
variable {defs : Body.Unit} {graph : Checked} {pc : Nat}
variable (c : Current schema w tbl space base policy pc slots mem cells l)
include c

theorem load (site : w.proc.code[pc]? = some (.step (.load dst d (.lit i)) y n))
    (fetch : w.worker.fetch (Vive.C.label pc) = some b)
    (h : loads w tbl pc plan dst d i y) (choice : Read tbl pc dst d i y b) :
    Moves schema w tbl space base policy alloc graph defs pc slots mem cells l := by
  obtain ⟨owned,lt,known,sized,next,flow_⟩ := h
  obtain ⟨id,data,words,src,val,rep⟩ := retained c.held owned
  obtain ⟨v,actual,logical⟩ := read rep lt known
  have raw : runOp policy slots mem (.load dst d (.lit i)) = .ok ⟨true,slots.set! dst (some (.word v)),mem⟩ := by
    simp [runOp,readWords,val,readArg,view _ _ logical,bind,Except.bind,pure,Except.pure]
  have physical : step alloc space defs w.worker ⟨Vive.C.label pc,cells⟩ [] l =
      atLabel w y (Body.put cells dst (.word v)) l := by
    cases choice with
    | direct =>
      apply movedOwner fetch
      have idx : Body.word cells (.lit i) = some i := rfl
      have bound : ¬data.size ≤ i.toNat := by rw [rep.physical]; omega
      simp [Vive.C.Mapped.Owners.Operation.execute,fetched src,idx,bound,actual]
    | cached found =>
      have same := c.echo
      rw [found] at same
      obtain ⟨_,z,buffer,hit,rhs⟩ := same
      cases Option.some.inj (buffer.symm.trans (fetched src))
      have eq : z = v := Option.some.inj (Option.some.inj (hit.symm.trans actual))
      subst z
      apply movedPlain fetch
      simp [Block.execute,Body.Expr.eval,rhs]
  have room_ : dst < slots.size := c.size ▸ sized.1
  exact advance (dst := y) c site raw rfl physical next.1 (by simp)
    (Holds.restrict (Holds.overwrite c.held room_ (.word (n := v))) next.2) rfl c.paired
    (c.balance.atNext flow_.1) (by rw [flow_.2]; trivial)

omit c in
theorem removed (held : Holds schema space mem row cells slots) (dst : Nat) : Holds schema space mem (erase row dst)
    (Vive.C.Mapped.Owners.put cells dst .empty) (slots.set! dst none) := by
  intro i ty has
  have neq : i ≠ dst := bne_iff_ne.mp (List.mem_filter.mp has).2
  rw [Vive.C.Mapped.Owners.put,Body.put,if_neg (by simpa using neq)]
  exact Holds.lost held none has

theorem drop (site : w.proc.code[pc]? = some (.step (.drop d) y n))
    (fetch : w.worker.fetch (Vive.C.label pc) = some (.owner (.drop d (Vive.C.label y))))
    (h : releases w tbl pc plan d y) :
    Moves schema w tbl space base policy alloc graph defs pc slots mem cells l := by
  obtain ⟨owned,next,was,clear⟩ := h
  obtain ⟨id,data,words,src,val,rep⟩ := retained c.held owned
  let after_ := release (.owner id words) mem
  let book := Vive.C.Mapped.Owners.free l ⟨some id,data⟩
  have kept : after_.regions = mem.regions := by simp [after_,release]
  have raw : runOp policy slots mem (.drop d) = .ok ⟨true,slots.set! d none,after_⟩ := by
    simp [after_,runOp,val,bind,Except.bind,pure,Except.pure]
  have physical : step alloc space defs w.worker ⟨Vive.C.label pc,cells⟩ [] l =
      atLabel w y (Vive.C.Mapped.Owners.put cells d .empty) book := by
    apply movedOwner fetch
    simp [Vive.C.Mapped.Owners.Operation.execute,fetched src,Vive.C.Mapped.Owners.Helpers.specified,book]
  rw [←rep.physical] at was
  exact advance (dst := y) c site raw rfl physical next.1 (by simp)
    (transport (Holds.restrict (removed c.held d) next.2) kept) kept
    (released c.paired (rep.physical.trans rep.logical.symm)) (c.balance.freed was) (by rw [clear]; trivial)

end ViveProofs.ABI.Mapped.Owners
