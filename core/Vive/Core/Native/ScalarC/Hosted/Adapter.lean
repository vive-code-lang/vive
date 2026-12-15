-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Hosted.Contract

/-! Match an inspected C provider adapter to one declared word ABI.
    Every assignment references its own output stage on precisely the
    exits that promise it. The declaration checker for complete units
    also checks the external function's ordered pointer modes. -/
namespace Vive.Core.Native.ScalarC.Hosted
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Handler)

abbrev Copies (h : Handler) (ps : Ports) (ok : Bool) :=
  (∀ pair ∈ h.writes ok, pair.1 = pair.2 ∧ (ps[pair.1]?).any (·.write ok)) ∧
  (∀ pair ∈ ps.zipIdx, (h.writes ok).lookup pair.2 = if pair.1.write ok then some pair.2 else none)

instance : Decidable (Copies h ps ok) := by
  let slots := Analysis.Indexed.ordinals ps
  let sources := Analysis.Associations.table (h.writes ok)
  have lookup : ∀ i : Nat, (h.writes ok).lookup i = sources[i]? :=
    fun i => (Analysis.Associations.lookup_table _ i).symm
  unfold Copies
  simp only [slots.property,lookup]
  infer_instance

abbrev Signature (h : Handler) (ps : Ports) :=
  h.operands = positions ps ∧ h.params.length = ps.length ∧ Copies h ps true ∧ Copies h ps false

abbrev Signatures := Vive.C.Scalar.Foreign.Prototypes Bool

abbrev Matches (table : Signatures) (h : Handler) :=
  table.lookup h.symbol = some (h.operands.map Option.isNone)

abbrev Prototype (ds : List String) (h : Handler) :=
  Matches (Vive.C.Scalar.Foreign.declarations ds) h

abbrev Declared (ds : Option (List String)) (h : Handler) :=
  ∀ rows ∈ ds.toList, Prototype rows h

abbrev Headers (ds : Option (List String)) := {t // t = ds.map Vive.C.Scalar.Foreign.declarations}

/-- Internal readers may omit declarations. With a complete C unit the
    shared table decides the same premise over the supplied strings. -/
def Headers.check (t : Headers ds) (h : Handler) : Decidable (Declared ds h) :=
  decidable_of_iff (t.val.all fun rows => decide (Matches rows h)) (by
    rw [t.property]
    cases ds <;> simp [Declared,Prototype,Option.all])

structure Adapter (registry : Catalog) (p : Checked) (texts : List String) (name symbol : String) (mixed := false) where
  proc : CheckedProc
  selected : p.findProc? name = some proc
  handler : Handler
  resolved : Vive.C.Scalar.Foreign.resolveIn mixed texts symbol = some handler
  external : proc.decl.nativeLeaf = some (.external handler.symbol)
  direct : Direct proc.decl
  registered : registry handler.symbol = some (ports proc.decl)
  shape : Signature handler (ports proc.decl)

def external (q : CheckedProc) (h : Handler) :=
  match q.decl.nativeLeaf with
  | some (.external name) => name == h.symbol
  | _ => false

theorem external_eq (yes : external q h) : q.decl.nativeLeaf = some (.external h.symbol) := by
  unfold external at yes
  split at yes
  · rename_i sym hit
    rw [beq_iff_eq.mp yes] at hit
    exact hit
  · contradiction

def inspectWith (mixed : Bool) (registry : Catalog) (p : Checked) (texts : List String) (name symbol : String)
    (found : {value // Vive.C.Scalar.Foreign.resolveIn mixed texts symbol = value} := ⟨_,rfl⟩) :
    Result (Adapter registry p texts name symbol mixed) :=
  match proc : p.findProc? name, parsed : found.val with
  | some q,some h =>
    if check : external q h ∧ Direct q.decl ∧ registry h.symbol = some (ports q.decl) ∧ Signature h (ports q.decl) then
      .ok ⟨q,proc,h,found.property.trans parsed,external_eq check.1,check.2.1,check.2.2.1,check.2.2.2⟩
    else .error s!"{name}: incompatible word provider ABI"
  | _,_ => .error s!"{name}: missing external word adapter '{symbol}'"

abbrev inspect := @inspectWith false

end Vive.Core.Native.ScalarC.Hosted
