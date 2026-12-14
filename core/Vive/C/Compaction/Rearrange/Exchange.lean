-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Types
import Vive.C.Compaction.Storage

/-! Resident exchanges in emitted C can use one temporary per leaf.
A parsed exchange performs three assignments on each pair of fields.
The order of the pairs is immaterial when the paths are distinct. -/
namespace Vive.C.Compaction.Rearrange

abbrev Path := List String
structure Leaf where
  path : Path
  type_ : String
  pointer : Bool := false
  deriving DecidableEq, Repr, Inhabited

def fields (types : Resources.Types) : Nat → String → Path → Option (List Leaf)
  | 0,_,_ => none
  | fuel+1,ty,root => do
    if ty == "vv_buffer" || ty == "vv_slots" then
      let data := Leaf.mk (root++["data"]) "void" true
      let used := if ty = "vv_slots" then [Leaf.mk (root++["used"]) "unsigned char" true] else []
      return [data] ++ used ++ [⟨root++["len"],"size_t",false⟩,⟨root++["cap"],"size_t",false⟩]
    if ty == "vv_compact" then
      let storage ← fields types fuel "vv_buffer" (root++["storage"])
      return storage ++ [⟨root++["kept"],"size_t",false⟩,⟨root++["read"],"size_t",false⟩]
    if ["vv_owner","uint64_t","uint8_t","uint16_t","uint32_t","int8_t","int16_t","int32_t","int64_t","bool","float","double"].contains ty then
      return [⟨root,ty,false⟩]
    let declared ← types.lookup ty
    let all ← match declared with
      | .product members => members.zipIdx.mapM fun (name,i) => fields types fuel name (root++[memberName i])
      | .object members => members.mapM fun f => fields types fuel f.type_ (root++[f.name])
      | _ => pure [[⟨root,ty,false⟩]]
    return all.flatten

structure Exchange where
  element : String
  leaves : List Leaf
  deriving DecidableEq, Repr

def Exchange.paths (e : Exchange) := e.leaves.map Leaf.path

structure Exchange.Complete (e : Exchange) (types : Resources.Types) : Prop where
  covers : fields types (types.length+1) e.element [] = some e.leaves
  once : e.paths.Nodup

def exchange? (types : Resources.Types) (element : String) : Option {e : Exchange // e.element = element ∧ e.Complete types} :=
  match h : fields types (types.length+1) element [] with
  | none => none
  | some leaves =>
    let e := Exchange.mk element leaves
    if ok : e.paths.Nodup then some ⟨e,rfl,h,ok⟩ else none

abbrev Contents (α : Type) := Path → α × α

def exchangeField (s : Contents α) (path : Path) : Contents α := fun k =>
  if k = path then
    let old := (s k).1
    ((s k).2,old)
  else s k

theorem exchangeFields (paths : List Path) (unique : paths.Nodup) (s : Contents α) (k : Path) :
    paths.foldl exchangeField s k = if k ∈ paths then ((s k).2,(s k).1) else s k := by
  induction paths generalizing s with
  | nil => simp
  | cons path paths ih =>
    obtain ⟨fresh,h⟩ := List.nodup_cons.mp unique
    rw [List.foldl_cons,ih h]
    by_cases hit : k = path <;> simp [exchangeField,hit,fresh]

theorem Exchange.Complete.transferred (h : Exchange.Complete e types) (s : Contents α)
    (layout : fields types (types.length+1) e.element [] = some members) (leaf : f ∈ members) :
    e.paths.foldl exchangeField s f.path = ((s f.path).2,(s f.path).1) := by
  have same := Option.some.inj (layout.symm.trans h.covers)
  rw [same] at leaf
  rw [exchangeFields _ h.once,if_pos (show f.path ∈ e.paths from List.mem_map.mpr ⟨f,leaf,rfl⟩)]

def swapped (b : Buffer α) (i j : Nat) (x y : α) : Buffer α :=
  { b with data := (b.data.write i y).write j x }

/-- The sequence of emitted leaf assignments realizes the abstract typed
cell update at every declared leaf, for any representation of its value. -/
theorem Exchange.Complete.physical (h : Exchange.Complete e types) (b : Buffer α) (read : α → Path → β)
    (left : b.data i = some x) (right : b.data j = some y)
    (layout : fields types (types.length+1) e.element [] = some members) (leaf : f ∈ members) :
    let pair := fun (b : Buffer α) path =>
      ((b.data i).map (fun v => read v path),(b.data j).map (fun v => read v path))
    e.paths.foldl exchangeField (pair b) f.path = pair (swapped b i j x y) f.path := by
  intro pair
  rw [h.transferred (pair b) layout leaf]
  by_cases eq : j = i
  · subst j
    cases Option.some.inj (left.symm.trans right)
    simp [pair,left,swapped,Cells.write]
  · simp [pair,left,right,eq,swapped,Cells.write]

end Vive.C.Compaction.Rearrange
