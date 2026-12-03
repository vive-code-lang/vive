-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Declarations
import Vive.Core.Native.MappedC.Bodies.Context

/-!
# Generated host record declarations

Starting from the public formals, follow nested record and typed
slice fields, including recursive schemas. For every reachable
record require its ordered physical member declaration in both the
translation unit and the public interface header. Discovery supplies
a finite candidate set whose closure is checked independently.
-/
namespace Vive.Core.Native.MappedC.Declarations
abbrev Physical := Vive.C.Mapped.Declarations.Record

def nominal : Ty → Option String
  | .host (.record name) | .host (.slice (.record name)) => some name
  | _ => none

def targets (types : List Ty) := types.filterMap nominal
def types (q : CheckedProc) := q.decl.args.map (·.ty)
def fields (r : Record) := r.fields.map Field.ty
def lookup (s : Schema) (n : String) := s.records.find? (·.name == n)

inductive Required (s : Schema) (ts : List Ty) : String → Prop where
  | arg (n : name ∈ targets ts) : Required s ts name
  | field (prior : Required s ts name) (rec_ : lookup s name = some r) (n : child ∈ targets (fields r)) :
      Required s ts child

def declaration (s : Schema) (r : Record) : Option Physical := do
  let tag ← s.binding.typeName? r.name
  let members ← r.fields.mapM fun f => do
    let mapping ← s.binding.field? r.name f.name
    guard (mapping.access matches .value)
    return (mapping.path,← Bodies.storage s (← logical f.ty))
  return ⟨tag,members⟩

def Appears (s : Schema) (impl header : List Physical) (r : Record) :=
  ∃ actual ∈ header, actual ∈ impl ∧ declaration s r = some actual

instance : Decidable (Appears s i h r) := by unfold Appears; infer_instance

def Declared (s : Schema) (types : List Ty) (impl header : List Physical) :=
  ∀ name, Required s types name → ∃ r, lookup s name = some r ∧ Appears s impl header r

private def contains (s : Schema) (impl header : List Physical) (keys : List String) (name : String) : Prop :=
  match lookup s name with
  | none => False
  | some r => targets (fields r) ⊆ keys ∧ Appears s impl header r

private instance : Decidable (contains s a b keys n) := by unfold contains; split <;> infer_instance

private theorem closure (base : targets ts ⊆ keys) (each : ∀ n ∈ keys, contains s a b keys n) :
    Declared s ts a b := by
  intro name required
  have included : name ∈ keys := by
    induction required with
    | arg n => exact base n
    | field _ at_ n ih =>
      have hit := each _ ih
      rw [contains,at_] at hit
      exact hit.1 n
  have hit := each _ included
  unfold contains at hit
  split at hit <;> try contradiction
  exact ⟨_,by assumption,hit.2⟩

def inspect (s : Schema) (ts : List Ty) (impl header : List Physical) : Option (PLift (Declared s ts impl header)) :=
  let names := (HostView.schema s.records ts).map Record.name
  if h : targets ts ⊆ names ∧ ∀ name ∈ names, contains s impl header names name then some ⟨closure h.1 h.2⟩ else none

def Complete (given : Bool) (s : Schema) (q : CheckedProc) (unit : C.Export) :=
  given = false → Declared s (types q) (Vive.C.Mapped.Declarations.read unit.unit.declarations) (Vive.C.Mapped.Declarations.read [unit.publicHeader])

def check (given : Bool) (s : Schema) (q : CheckedProc) (unit : C.Export) : Result (PLift (Complete given s q unit)) :=
  if existing : given then .ok ⟨by intro h; simp [existing] at h⟩ else
    match inspect s (types q) (Vive.C.Mapped.Declarations.read unit.unit.declarations) (Vive.C.Mapped.Declarations.read [unit.publicHeader]) with
    | none => .error "missing generated record declaration in the public header or C unit"
    | some cert => .ok ⟨fun _ => cert.down⟩

end Vive.Core.Native.MappedC.Declarations
