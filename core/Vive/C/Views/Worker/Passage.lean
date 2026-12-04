-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Worker.Program

/-! Consecutive internal C label steps. The resolver closes every
    call on the path, so none of the steps can query a provider. -/
namespace Vive.C.Views.Program

def ClosedAt (find : Resolver) (w : Worker) (l : String) :=
  ∀ site, w.fetch l = some (.call site) → (find site.symbol).isSome

inductive Passage (find : Resolver) (host : ByteIO.Host) : Nat → Next → Next → Prop where
  | done : Passage find host 0 src src
  | step (local_ : ClosedAt find w f.label) (more : Passage find host n (advance find w f ks host) dst) :
      Passage find host (n+1) (.go w f ks) dst

theorem Passage.then_ (a : Passage find host n x y) (b : Passage find host k y z) :
    Passage find host (k+n) x z := by
  induction a with
  | done => exact b
  | step local_ _ ih => exact .step local_ (ih b)

theorem Passage.rest (pass : Passage find host (n+1) (.go w f ks) target) :
    Passage find host n (advance find w f ks host) target := by cases pass; assumption

theorem Passage.closed (pass : Passage find host (n+1) (.go w f ks) target) : ClosedAt find w f.label := by
  cases pass; assumption

end Vive.C.Views.Program
