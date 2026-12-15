-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Groups.Routes

/-! Gather the Reference actuals, initialize the C formal parameters
    and relate both new frames at their entry. -/
namespace ViveProofs.Renderer.Groups
open Vive.Core Reference Native
open Vive.C.Scalar
open Renderer.Workers
open ScalarC.Group
open ScalarC.Workers (binding)
variable {p : Checked} {texts : List String} {notes : Typing.Notes} {types : List Ty}
variable {b : Bridge p texts} {claims : List Transfers.Formal} {i j : Nat} {s : Slots} {store : Store}

abbrev Stored (f : Member p texts) := Aligned f.worker f.worker.address
abbrev Before (b : Bridge p texts) (notes : Typing.Notes) := Supplied (b.mask notes b.pc)

abbrev input (b : Bridge p texts) (s : Slots) := entrySlots b.callee.proc (gatherArgs s b.args)
abbrev copied (b : Bridge p texts) (store : Store) := b.site.transferred b.callee.worker.params b.caller.worker.address store
def privateFrame (b : Bridge p texts) (store : Store) : Store :=
  fun i => if i < b.callee.worker.params.length then copied b store i else b.callee.worker.storage [] i

theorem passed {caller : Member p texts} {site : Invocation} {params : List Variable} {src dst : Variable}
    (parent : binding caller.worker i = some src) (child : params[j]? = some dst)
    (actual : site.args[j]? = some ⟨src.place,dst.pointer⟩) (same : src.ty = dst.ty)
    (present : dst.pointer = false → Present s i) (live : Stored caller store s) :
    site.transferred params caller.worker.address store j = store (caller.worker.address src.place) := by
  simp only [Invocation.transferred,actual,child,Option.bind_some]
  cases hp : dst.pointer
  · obtain ⟨u,seen⟩ := present hp
    obtain ⟨n,cell,value,_⟩ := live.read parent seen
    rw [same] at cell value
    simp [Actual.pass,hp,cell,convert_id value,guard]
  · obtain ⟨old,cell⟩ := live.allocated parent
    rw [same] at cell
    simp [Actual.pass,hp,cell,guard]

theorem incoming (path : Route b notes claims i j) (live : Stored b.caller store s) (ready : Before b notes s) :
    copied b store j = store (b.caller.worker.address path.source.place) := by
  refine passed path.parent path.child path.actual path.same ?_ live
  exact fun hp => ready _ (path.live (by simp [hp])) (live.bound path.parent)

theorem entered (valid : b.Valid notes claims types) (live : Stored b.caller store s) (ready : Before b notes s) :
    b.site.enter b.callee.worker.params (b.callee.worker.storage []) b.caller.worker.address store =
      some (privateFrame b store) := by
  have ar := valid.2.1.2.2.1.trans (arity valid)
  have passed : ∀ j ∈ List.range b.callee.worker.params.length, (copied b store j).isSome := by
    intro j hj
    obtain ⟨i,_,⟨path⟩⟩ := routeAt valid (List.mem_range.mp hj)
    obtain ⟨_,cell⟩ := live.allocated path.parent
    rw [incoming path live ready,cell]; rfl
  unfold Invocation.enter
  rw [if_pos ⟨valid.2.1.1,ar,passed⟩]
  rfl

theorem aligned (valid : b.Valid notes claims types) (live : Stored b.caller store s) (ready : Before b notes s) :
    Stored b.callee (privateFrame b store) (input b s) := by
  have count : (gatherArgs s b.args).size = b.callee.worker.params.length := by simp [arity valid]
  have idx := indexedMember b.callee
  refine ⟨fun hit => entry_bound b.callee.entry.2.1 count hit,?_⟩
  intro j v var
  by_cases formal : j < b.callee.worker.params.length
  · rw [in_params formal] at var
    obtain ⟨i,pos,⟨path⟩⟩ := routeAt valid formal
    cases Option.some.inj (var.symm.trans path.child)
    have obj := live.object i _ path.parent
    rw [path.same] at obj
    unfold privateFrame input
    rw [idx.parameter path.child,if_pos formal,incoming path live ready,entered_slot pos (live.bound path.parent)]
    exact obj
  obtain ⟨outside,cell⟩ := idx.freshLocal (by omega) var
  refine ⟨none,?_,?_⟩
  · unfold privateFrame
    rw [if_neg (by omega),cell]
  · intro u hit
    have supplied := supplied_arg b.callee.entry.2.2.1 hit
    have inside := (Array.getElem?_eq_some_iff.mp supplied).1
    omega

theorem initialized (valid : b.Valid notes claims types) (live : Stored b.caller store s) (ready : Before b notes s) :
    Initialized b.callee.proc (input b s) := by
  intro j slot at_ need
  have count := param_count b.callee.entry.2.1
  by_cases arg : j < b.callee.proc.decl.args.length
  · rw [Proc.slots,List.getElem?_append_left arg] at at_
    obtain ⟨i,pos,⟨path⟩⟩ := routeAt valid (count ▸ arg)
    have needed : path.slot.live := by rwa [Option.some.inj (path.decl.symm.trans at_)]
    have thisSlot := ready i (path.live (by simp [needed])) (live.bound path.parent)
    unfold Present input
    rwa [entered_slot pos (live.bound path.parent)]
  rw [Proc.slots,List.getElem?_append_right (by omega)] at at_
  have vacant := b.callee.entry.2.2.2.1 slot (List.mem_of_getElem? at_)
  rw [vacant] at need
  cases need

theorem ready_call {root : String} (typed : Typing.WellTyped p root notes) (valid : b.Valid notes claims types)
    (site : b.caller.proc.code[b.pc]? = some (.step (.call b.callee.key.1 types b.args []) b.yes b.no))
    (current : Ready p root notes b.caller.proc b.pc s) (live : Stored b.caller store s) :
    Ready p root notes b.callee.proc 0 (input b s) :=
  Ready.entry typed (.call current.reached site b.callee.source b.callee.entry.1)
    (initialized_entry (initialized valid live current.supplied))

end ViveProofs.Renderer.Groups
