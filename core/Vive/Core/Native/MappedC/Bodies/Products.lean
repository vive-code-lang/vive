-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Context

/-! Packing transfers ordered fields to the new record. Unpacking
transfers them into destination cells. The consumed slots drop out
of the successor facts. -/
namespace Vive.Core.Native.MappedC.Bodies
open Vive.C.Mapped.Body (ProductMove Block)
namespace Products

def source (move_ : ProductMove) : Op :=
  if move_.pack then .pack move_.object move_.fields else .unpack move_.object move_.fields

def retire (r : Row) (fields : List Nat) := fields.foldl erase r

def kind (w : Context) (i : Nat) := (w.sort i).getD .word

def fill (w : Context) (r : Row) (fields : List Nat) := fields.foldl (fun next i => emit next i (kind w i)) r

def after (w : Context) (name : Ty) (r : Row) (m : ProductMove) :=
  if m.pack then emit (retire r m.fields) m.object (.product name)
  else fill w (erase r m.object) m.fields

def members (s : Schema) : Logical → Option (List Logical)
  | .product name => s.members? name
  | _ => none

/-- Check each singleton constructor sharing the outer C location.
    An intermediate logical temporary is live only up to the next pack. -/
inductive Build (s : Schema) (w : Context) (target : Nat) : Row → Nat → Nat → Logical → Nat → Prop where
  | done (arrive : w.next pc (emit r target t)) : Build s w target r pc target t 0
  | field (site : w.proc.code[pc]? = some (.step (.pack dst [src]) y n))
      (jump : w.worker.fetch (C.label pc) = some (.jump (C.label y)))
      (shape : s.members? name = some [t]) (room : w.valid dst (.product name))
      (follow : Build s w target (erase (erase r src) dst) y dst (.product name) depth) :
      Build s w target r pc src t (depth+1)

def build? (s : Schema) (w : Context) (target : Nat) (r : Row) (pc src : Nat) (t : Logical)
    (depth : Nat) : Option (PLift (Build s w target r pc src t depth)) :=
  match depth with
  | 0 =>
    if h : target = src ∧ w.next pc (emit r target t) then some ⟨h.1 ▸ .done h.2⟩ else none
  | depth+1 => do
    match site : w.proc.code[pc]? with
    | some (IR.Instruction.step (Operation.pack dst [input]) y _) =>
      let .product name ← w.sort dst | none
      if h : input = src ∧ w.worker.fetch (C.label pc) = some (.jump (C.label y)) ∧
          s.members? name = some [t] ∧ w.valid dst (.product name) then
        let follow ← build? s w target (erase (erase r src) dst) y dst (.product name) depth
        return ⟨.field (h.1 ▸ site) h.2.1 h.2.2.1 h.2.2.2 follow.down⟩
      none
    | _ => none

def memberType (s : Schema) (ty : Logical) (path : List Nat) : Option Logical :=
  path.foldlM (fun t i => match t with
    | .product name => (s.members? name).bind (·[i]?)
    | _ => none) ty

/-- One transfer is also an unpack of a singleton. The C reader
    keeps that form until the source instruction disambiguates it. -/
def projection (src dst : Nat) (rev : List Nat) (next : String) : Block :=
  match rev with
  | [j] => .product ⟨false,src,[dst],j⟩ next
  | _ => .assign dst (.member src rev.reverse) next

def Ready (s : Schema) (w : Context) (r : Row) (name : Ty) (m : ProductMove) :=
  m.first = 0 ∧ s.members? name = some (m.fields.map (kind w)) ∧ w.valid m.object (.product name) ∧
    if m.pack then ∀ i ∈ m.fields, (i,kind w i) ∈ r
    else (m.object,.product name) ∈ r ∧ ∀ i ∈ m.fields, w.valid i (kind w i)

instance : Decidable (Ready s w r name m) := by unfold Ready; infer_instance

def injected (s : Schema) (r : Row) (dst : Nat) (ty : Ty) (tag : Nat) (ids : List Nat) :=
  emit (retire r ids) dst (.product ty) ++
    (List.range (s.tags ty)).filterMap (fun i => if i = tag then none else some (dst,.excluded i))

def Certain (s : Schema) (r : Row) (ty : Ty) (src tag : Nat) :=
  ∀ j ∈ List.range (s.tags ty), j ≠ tag → (src,.excluded j) ∈ r

def Opens (s : Schema) (w : Context) (r : Row) (ty : Ty) (src tag first : Nat) (ids : List Nat)
    (yes no : Nat) (block : Vive.C.Mapped.Body.Block) :=
  (src,.product ty) ∈ r ∧ s.arm? ty tag = some (first,ids.map (kind w)) ∧
    ((block = .jump (C.label no) ∧ (src,.excluded tag) ∈ r ∧ w.next no r) ∨
  (∀ i ∈ ids, w.valid i (kind w i)) ∧ w.next yes (fill w (erase r src) ids) ∧
    ((block = .extract src first ids (C.label yes) (some (tag,C.label no)) ∧ w.next no ((src,.excluded tag)::r)) ∨
     ((block = .extract src first ids (C.label yes) none ∨ (ids = [] ∧ block = .jump (C.label yes))) ∧
       Certain s r ty src tag)))

instance : Decidable (Opens s w r ty src tag first ids yes no block) := by unfold Opens Certain; infer_instance

end Products
end Vive.Core.Native.MappedC.Bodies
