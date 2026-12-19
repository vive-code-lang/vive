-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Framed.Grants.Check
import Vive.Compiler.Correspondence.Framed.Reassembly

namespace Vive.Compiler.Correspondence.Framed.Address
open Core

/-- Follow the declared path using the same child slots that serve
    the worker's input. -/
def track (p : Frame.Order.Program) (q : CheckedProc) (owner : Nat) (keys : List String) (leaf : Nat) : Residence.Track :=
  ⟨p.script,q,⟨owner,FieldLoan.trail p owner keys⟩,leaf⟩

def Protected (s : PlaceScope) (p : Frame.Order.Program) (q : CheckedProc) (e : Surface.Expr) :=
  ∀ root keys, supplied p.script s e = some (root,keys) → keys ≠ [] → ∀ owner leaf, Stored p (root,keys) owner leaf →
    (track p q owner keys leaf).Valid

private def protect (s : PlaceScope) (p : Frame.Order.Program) (q : CheckedProc) (e : Surface.Expr) :
    Result (PLift (Protected s p q e)) := do
  match path_ : supplied p.script s e with
  | none => return ⟨by simp [Protected,path_]⟩
  | some (_,[]) => return ⟨by simp [Protected,path_]⟩
  | some (place,k::ks) =>
    match pos : ownerSlot p.script place with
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

def Complete (plan : InvocationPlan) (inv : Invocation) (p : Frame.Order.Program) (q : CheckedProc) :=
  Valid plan inv p q ∧ (∀ e ∈ plan.arguments.expanded, Protected plan.arguments.scope p q e) ∧
  Grants.All plan inv p q

def check (plan : InvocationPlan) (inv : Invocation) (sites : Indexed.Sites p q)
    (positions : inv.Positions plan.signature) (selected : positions = inv.positions plan.signature) :
    Result (PLift (Complete plan inv p q)) :=
  if valid : Matches plan inv sites.pcs positions then do
    let ready ← Certification.all (protect plan.arguments.scope p q) plan.arguments.expanded
    let grants ← Grants.check plan inv sites positions
    return ⟨⟨sites.pcs,selected ▸ valid⟩,ready.down,grants.down⟩
  else .error "changed an edited or moved place in the invocation"

end Vive.Compiler.Correspondence.Framed.Address
