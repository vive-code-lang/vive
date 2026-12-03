-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Keys

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace Parameter

def code (selector : UInt64) (call_ : String) : List Instr :=
  [.step (.set 3 (.lit selector)) 1 1,
   .step (.call call_ [] [0,1,3,2] []) 2 3,
   .ret true,
   .ret false]

structure Wrapped (selector : UInt64) (p : Checked) (q : CheckedProc) (inner : CheckedProc → Type) where
  call_ : Target p
  body : Body q (code selector call_.name) 1
  worker : inner call_.proc

def wrap (selector : UInt64) (p : Checked) (q : CheckedProc) (read : (t : CheckedProc) → Option (worker t)) :
    Option (Wrapped selector p q worker) := do
  let call_ ← target p q 1
  let body ← body? q (code selector call_.name) 1
  let w ← read call_.proc
  return ⟨call_,body.down,w⟩

def args (x y out : Option Value) := #[x,y,out]

def params (x y : Option Value) (selector : UInt64) (out : Option Value) := #[x,y,word selector,out]

theorem Wrapped.forward {model : CheckedProc → Type} (g : Wrapped selector p q model)
    (ran : Returns p pol fuel (Machine.frame g.call_.proc (params x y selector none)) m ok (params x y selector out) m) :
    ∃ n, Returns p pol n (Machine.frame q (args x y none)) m ok (args x y out) m := by
  apply StructuralKeys.Owned.returns
  let s := (Bank.empty.set 0 x).set 1 y
  refine Produces.start g.body (s := s) (n := 4) ?_ rfl
  refine At.write (g.body.site 0) 3 selector rfl ?_
  refine At.call g.call_ (g.body.site 1) (·.set 2 out) ran rfl (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
  cases ok with
  | true => exact At.finish (g.body.site 2) (args x y out) rfl ⟨rfl,rfl,rfl⟩
  | false => exact At.finish (g.body.site 3) (args x y out) rfl ⟨rfl,rfl,rfl⟩

end Parameter

end ViveProofs.Libraries.Slices
