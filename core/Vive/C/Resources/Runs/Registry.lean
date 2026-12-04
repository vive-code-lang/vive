-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Registry

/-! Resolve the visited child from the declared element type and
callee. The sparse root uses the header membership helper and
the ordinary child destructor on each selected cell. -/
namespace Vive.C.Resources.Runs

def endpoint (r : Registry) (alias sym : String) : Option Call := do
  let (f,_) ← r.find? sym
  guard (alias = "vv_slots" ∧ f.pointee = alias ∧ f.parameter = "p")
  let [.runs call] := f.body | none
  return call

def resolve (r : Registry) (alias sym : String) :=
  match endpoint r alias sym with
  | none => r.plan alias sym
  | some c => (r.plan c.cast c.callee).map (Plan.store .slots (some c.cast))

def used (r : Registry) := r.functions.any fun (f,_) => f.body matches [.runs _]

theorem target (r : Registry) (read : endpoint r alias sym = some c)
    (hit : resolve r alias sym = some body) :
    ∃ elem, r.plan c.cast c.callee = some elem ∧ body = .store .slots (some c.cast) elem := by
  rw [resolve,read] at hit
  obtain ⟨_,p,rfl⟩ := Option.map_eq_some'.mp hit
  exact ⟨_,p,rfl⟩

end Vive.C.Resources.Runs
