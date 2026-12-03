-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
    (readByteView r.values 0).toOption.any fun v => v.region == i && v.length == i + 2

private def Witness (p : Checked) (root : CheckedProc) (tick : Nat) :=
  let (x,m) := Runnable.boot root args mem
  ∃ t w path r k, Internal p {} {} tick always x m t w ∧ Issued p w t path r k ∧
    Uses p {} {} tick always t w r k ∧ k none = (t,w) ∧ expected tick r

private theorem witness (first : inspect p {} {} i (Runnable.boot q args mem).2 (Runnable.boot q args mem).1 = .ok (t,w,none))
    (second : inspect p {} {} i w t = .ok (u,z,some r)) (right : expected i r) : Witness p q i := by
  cases interaction first with
  | local_ act =>
    cases interaction second with
    | call issued use_ => exact ⟨_,_,_,_,_,act,issued,use_,issued.suspended,right⟩

private def turn (p : Checked) (q : CheckedProc) (i : Nat) : Result (PLift (Witness p q i)) :=
  match first : inspect p {} {} i (Runnable.boot q args mem).2 (Runnable.boot q args mem).1 with
  | .ok (t,w,none) =>
    match second : inspect p {} {} i w t with
    | .ok (_,_,some r) =>
      if right : expected i r then .ok ⟨witness first second right⟩ else .error "wrong provider view"
    | _ => .error "expected a child call"
  | _ => .error "expected a local fork"

run_cmd
  let files ← Vive.Source.load "../../core/bench/foreign/writable-view/writes.vive"
  let program ← IO.ofExcept (Vive.Compiler.fromFiles files)
  let (p,_) ← IO.ofExcept (program.prepareRoots "joined")
  let plan ← IO.ofExcept (certify (Vive.Compiler.Inspect.declarations p) p "joined")
  for i in [0,1] do
    discard <| IO.ofExcept (turn p plan.root i)
  let arena ← Vive.Source.load "../../core/bench/concurrency/destinations/group.vive"
  discard <| IO.ofExcept (certifyFiles arena "group")
