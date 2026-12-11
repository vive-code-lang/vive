-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

@[nospecialize] def travel? [DecidableEq W] [DecidableEq V] {e : Adapter.World I W V} {p : Checked}
    (r : Adapter.Reader e p) (q : CheckedProc) {goal : Goal W V} (test : Test goal)
    (pc : Nat) (s : Adapter.Template W V) (m := 0) : Option (Travel e p q goal pc s m) :=
  let boundary := Adapter.Reader.Boundary.test fun stop out final _ _ path =>
    (test stop out final).map fun done => ⟨stop,out,final,done.down,fun x ks => by
      obtain ⟨n,_,span⟩ := path.span x ks
      exact ⟨n,span⟩⟩
  r.follow r.summarize? boundary (q.code.size+1) true (.here pc s)

end Vive.Compiler.Correspondence.Region.Reference
