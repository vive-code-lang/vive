-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Entry

/-! Parameter modes and qualified nominal types for resource libraries. -/
namespace ViveProofs.Libraries
variable {o : Supplied.Origin} {s : Supplied.Snapshot o}
open Vive.Surface (ParamMode Ty)

local instance : DecidableEq ParamMode := fun x y => by
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

structure Contract where
  parameters : List (ParamMode × Ty)
  result : Ty

def Entry.modes (e : Entry s root) : List ParamMode :=
  match e.source.fn.decl.value with
  | .function f => f.params.toList.map (·.mode)
  | _ => []

def Contract.matches (d : Contract) (e : Entry s root) :=
  e.modes = d.parameters.map Prod.fst ∧
  e.source.fn.params.toList.map Prod.snd = d.parameters.map Prod.snd ∧
  e.source.fn.result = d.result
instance (d : Contract) (e : Entry s root) : Decidable (d.matches e) := by
  unfold Contract.matches
  infer_instance

/-- Check the declared signature inside the imported module. A scoped
    observer can have a different result type from its producer. -/
def Contract.declared (d : Contract) (e : Entry s root) (name : String) :=
  (e.source.types.signatures[name]?).map (fun f => (f.modes.toList,f.params.toList.map Prod.snd,f.result)) =
    some (d.parameters.map Prod.fst,d.parameters.map Prod.snd,d.result)

instance (d : Contract) (e : Entry s root) (name : String) : Decidable (d.declared e name) := by
  unfold Contract.declared; infer_instance

def Entry.interval (e : Entry s root) (ty : Ty) : Option (Int × Int) :=
  (e.source.types.domain ty).map fun t => (t.lower,t.upper)

open Vive.Core (Checked CheckedProc Result)

structure Bound (s : Supplied.Snapshot o) (root : String) (spec : Contract)
    (domains : Entry s root → Prop) (proof : Checked → CheckedProc → Type) where
  entry : Entry s root
  nominal : domains entry
  public_ : spec.matches entry
  worker : proof entry.graph entry.proc

def bindContract (t : Supplied.Translation s root) (name : String) (spec : Contract)
    (domains : Entry s root → Prop) [∀ e, Decidable (domains e)]
    {proof : Checked → CheckedProc → Type} (check : (p : Checked) → (q : CheckedProc) → Option (proof p q)) :
    Result (Bound s root spec domains proof) := do
  let e ← Entry.ofSelection t
  if h : domains e ∧ spec.matches e then
    let some w := check e.graph e.proc | throw s!"'{root}' does not implement {name}"
    return ⟨e,h.1,h.2,w⟩
  else throw s!"'{root}' has a different declaration from {name}"

end ViveProofs.Libraries
