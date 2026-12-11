-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module
import Vive.Core.Declarations.Linked
import Lean
import ViveProofs.Concurrency.External

/-! The two children call the same external procedure with different
    views. Either priority reaches its own request after the fork.
    The request determines the next step for every provider. -/
open Vive.Core Reference Interleaving
open ViveProofs.Concurrency.External

private def args : Slots := #[some (.byteView ⟨0,0,2⟩),some (.byteView ⟨1,0,3⟩)]
private def mem : Memory := { regions := #[⟨#[1,2]⟩,⟨#[3,4,5]⟩] }
private def always : Scheduler.Activation → Bool := fun _ => true

private def expected (i : Nat) (r : Request) :=
  r.declaration.name == "zero" && r.values.size == 1 &&
    (readByteView r.values 0).toOption.any fun v => v.region == .stored i && v.length == i + 2

private def bond (_ : Unit) (_ : Ownership.Asset) := 0
private def silent : Hosted.Driver Unit := fun _ _ _ _ => .ok (none,())

private def pairOfViews (d : Proc) :=
  d.args.length = 2 ∧ ∀ slot ∈ d.args, slot.live = true ∧ slot.ty = .mutbytes

private instance (d : Proc) : Decidable (pairOfViews d) := by unfold pairOfViews; infer_instance

private theorem typed (ok : pairOfViews d) : FrameOccupancy.Composition.Inputs records d args := by
  have byte {slot : Slot} {i : Nat} (hit : d.args[i]? = some slot) : ∃ view, args[i]! = some (.byteView view) := by
    have := (List.getElem?_eq_some_iff.mp hit).1
    have width := ok.1
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> exact ⟨_,rfl⟩
  refine ⟨ok.1.symm,?_,fun _ _ h _ _ => byte h,?_⟩
  · intro i slot hit
    obtain ⟨_,frame⟩ := byte hit
    rw [←CallInventory.value_eq_join,frame,(ok.2 slot (List.mem_of_getElem? hit)).1]
    rfl
  · intro i slot hit _
    obtain ⟨v,frame⟩ := byte hit
    rw [(ok.2 slot (List.mem_of_getElem? hit)).2]
    exact ⟨.byteView v,frame,.bytes⟩

private def Witness (p : Checked) (root : CheckedProc) (tick : Nat) :=
  let (x,m) := Runnable.boot root args mem
  ∃ t w path r k, Internal p {} {} tick always x m t w ∧ Issued p w t path r k ∧ Located p w t path r k ∧
    Uses p {} {} tick always t w r k ∧ k none = (t,w) ∧ expected tick r

private theorem witness (c : Plan p name) (needs : Needs c.method p c.root args mem (bond ()))
    (first : inspect p {} {} i (Runnable.boot c.root args mem).2 (Runnable.boot c.root args mem).1 = .ok (t,w,none))
    (second : inspect p {} {} i w t = .ok (u,z,some r)) (right : expected i r) : Witness p c.root i := by
  cases interaction first with
  | local_ act =>
    cases interaction second with
    | call =>
      have h : c.history bond silent {} {} (fun _ => always) args mem () [i] t w () := by
        refine .step ?_ (act silent ()) .empty
        intro _ _ _ found _
        cases first.symm.trans found
      obtain ⟨_,_,issued,loc,use_⟩ := Plan.pending needs h second
      exact ⟨_,_,_,_,_,act,issued,loc,use_,issued.suspended,right⟩

private def turn (c : Plan p name) (i : Nat) : Result (PLift (Witness p c.root i)) := do
  let need : PLift (Needs c.method p c.root args mem (bond ())) ←
    if h : c.method = Method.regular ∧ pairOfViews c.root.decl then pure (show PLift (Needs c.method p c.root args mem (bond ())) from ⟨typed h.2,by rw [h.1]; trivial⟩)
    else throw "expected two mutable byte inputs"
  match first : inspect p {} {} i (Runnable.boot c.root args mem).2 (Runnable.boot c.root args mem).1 with
  | .ok (t,w,none) =>
    match second : inspect p {} {} i w t with
    | .ok (_,_,some r) =>
      if right : expected i r then .ok ⟨witness c need.down first second right⟩ else .error "wrong provider view"
    | _ => .error "expected a child call"
  | _ => .error "expected a local fork"

run_cmd
  let files ← Vive.Source.load "../../core/bench/foreign/writable-view/writes.vive"
  let program ← IO.ofExcept (Vive.Compiler.fromFiles files)
  let (p,_) ← IO.ofExcept (program.prepareRoots "joined")
  let plan ← IO.ofExcept (certify p.declarations p "joined")
  for i in [0,1] do
    discard <| IO.ofExcept (turn plan i)
  let arena ← Vive.Source.load "../../core/bench/concurrency/destinations/group.vive"
  discard <| IO.ofExcept (certifyFiles arena "group")
