-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Check
import Vive.Compiler.Correspondence.Framed.Reassembly

namespace Vive.Compiler.Correspondence.Framed.Address
open Core

/-- Follow the declared path using the same child slots that serve
    the worker's input. -/
def track (p : Frame.Order.Program) (q : CheckedProc) (owner : Nat) (keys : List String) (leaf : Nat) : Residence.Track :=
  ⟨p.script,q,⟨owner,FieldLoan.trail p owner keys⟩,leaf⟩

def Protected (s : PlaceScope) (p : Frame.Order.Program) (q : CheckedProc) (e : Surface.Expr) :=
  ∀ root keys, direct p.script s e = some (root,keys) → keys ≠ [] → ∀ owner leaf, Stored p (root,keys) owner leaf →
    (track p q owner keys leaf).Valid

private def protect (s : PlaceScope) (p : Frame.Order.Program) (q : CheckedProc) (e : Surface.Expr) :
    Result (PLift (Protected s p q e)) := do
  match path_ : direct p.script s e with
  | none => return ⟨by simp [Protected,path_]⟩
  | some (_,[]) => return ⟨by simp [Protected,path_]⟩
  | some (place,k::ks) =>
    match pos : Capture.operand p.script place with
    | .ok (.reg index) =>
      let parts := FieldLoan.trail p index (k::ks)
      let sub := Residence.Place.storage index parts parts.length
      let ok ← (track p q index (k::ks) sub).check
      return ⟨by
        intro root keys hit _ parent child source
        cases Option.some.inj (hit.symm.trans path_)
        cases Except.ok.inj (source.1.symm.trans pos)
        have eq := Residence.Place.endpoint (FieldLoan.Opened.traced source.2)
        rw [←eq]
        exact ok.down⟩
    | _ => throw s!"unresolved edited field in '{place}'"

private def every (s : PlaceScope) (p : Frame.Order.Program) (q : CheckedProc) :
    (xs : List Surface.Expr) → Result (PLift (∀ x ∈ xs, Protected s p q x))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let head ← protect s p q x
    let tail_ ← every s p q xs
    return ⟨List.forall_mem_cons.mpr ⟨head.down,tail_.down⟩⟩

def Complete (plan : InvocationPlan) (inv : Invocation) (p : Frame.Order.Program) (q : CheckedProc) :=
  Valid plan inv p q.decl.slots.length ∧ (∀ e ∈ plan.arguments.expanded, Protected plan.arguments.scope p q e) ∧
  Grants.All plan inv p q

def check (plan : InvocationPlan) (inv : Invocation) (p : Frame.Order.Program) (q : CheckedProc) :
    Result (PLift (Complete plan inv p q)) :=
  if valid : Valid plan inv p q.decl.slots.length then do
    let ready ← every plan.arguments.scope p q plan.arguments.expanded
    let grants ← Grants.check plan inv p q
    return ⟨valid,ready.down,grants.down⟩
  else .error "changed an edited or moved place in the invocation"

end Vive.Compiler.Correspondence.Framed.Address
