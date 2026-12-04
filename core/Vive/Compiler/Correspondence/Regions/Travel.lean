-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Regions.Returns
import Vive.Core.Reference.Library.Adapter.Reader

/-! Follow the actual local instructions and selected workers from
    an arbitrary live frame up to a source-defined boundary. -/
namespace Vive.Compiler.Correspondence.Region.Reference
open Core Core.Reference Machine Library
variable {I W V : Type}

abbrev Goal (W V : Type) := Nat → Adapter.Template W V → Nat → Prop

structure Travel (e : Adapter.World I W V) (p : Checked) (q : CheckedProc) (goal : Goal W V)
    (pc : Nat) (s : Adapter.Template W V) (m : Nat) where
  stop : Nat
  out : Adapter.Template W V
  final : Nat
  done : goal stop out final
  path : ∀ x ks, ∃ n, Span p (e x).policy n (.next (Adapter.site e q pc s x) ks ((e x).memory m))
    (.next (Adapter.site e q stop out x) ks ((e x).memory final))

abbrev Test (g : Goal W V) := (pc : Nat) → (s : Adapter.Template W V) → (m : Nat) → Option (PLift (g pc s m))

private def follow (env : Adapter.World I W V) (p : Checked) (q : CheckedProc) {goal : Goal W V} (test : Test goal) :
    Adapter.Reader.PathOps env p q (Travel env p q goal) where
  stop? pc s m := (test pc s m).map fun x => ⟨pc,s,m,x.down,fun _ _ => ⟨0,.nil⟩⟩
  ret? _ := none
  jump site tail_ := ⟨_,_,_,tail_.done,fun x ks => by
    obtain ⟨n,rest⟩ := tail_.path x ks
    exact ⟨n+1,.next (by simp [advance,Adapter.site,site,Pure.pure,Except.pure]) rest⟩⟩
  step site val tail_ := ⟨_,_,_,tail_.done,fun x ks => by
    obtain ⟨n,rest⟩ := tail_.path x ks
    exact ⟨n+1,.next (Library.advance_step site (val.sound x)) rest⟩⟩
  call site found plain binding worker enough tail_ := ⟨_,_,_,tail_.done,fun x ks => by
    obtain ⟨n,rest⟩ := tail_.path x ks
    obtain ⟨k,_,go⟩ := Span.call (f:=⟨q,_,_⟩) (ks:=ks) site (binding.prepare x) found plain
      (worker.returns x) (binding.resume x worker.out enough)
    exact ⟨_,go.append rest⟩⟩

@[nospecialize] def travel? [DecidableEq W] [DecidableEq V] {e : Adapter.World I W V} {p : Checked}
    (r : Adapter.Reader e p) (q : CheckedProc) {goal : Goal W V} (test : Test goal)
    (pc : Nat) (s : Adapter.Template W V) (m := 0) :=
  r.follow r.summarize? (follow e p q test) (q.code.size+1) true pc s m

end Vive.Compiler.Correspondence.Region.Reference
