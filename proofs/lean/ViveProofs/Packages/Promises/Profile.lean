-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Change

/-! Invariant parts of the public calling convention. Names in a client
    signature are the contract's names after formal-position renaming. -/
namespace ViveProofs.Packages.Contracts.Frame
open Lean Vive.Core Vive.Compiler.Package

abbrev Rows := List (String × Option Json)

def specified (xs : Rows) := xs.filterMap fun x => x.2.map (x.1,·)

private def put (j : Json) (row : String × Option Json) := row.2.elim j (j.setObjVal! row.1)

private theorem build (xs : Wire.Object.Fields) (ys : Rows) :
    Json.mkObj (xs ++ specified ys) = ys.foldl put (Json.mkObj xs) := by
  induction ys generalizing xs with
  | nil => simp [specified]
  | cons x ys ih =>
    obtain ⟨k,_|v⟩ := x
    · simpa [specified,put] using ih xs
    · simpa [List.append_assoc,Wire.Object.last,put,specified] using ih (xs ++ [(k,v)])

private theorem flag (j : Json) (k : String) (b : Bool) (v : Json) :
    put j (k,if b then some v else none) = if b then j.setObjVal! k v else j := by cases b <;> rfl

private theorem choose (j : Json) (k : String) (b : Option α) (f : α → Json) :
    put j (k,b.map f) = match b with | some x => j.setObjVal! k (f x) | none => j := by cases b <;> rfl

def relation : LoanOrigin String → String
  | .exact .. => "from" | .product .. => "both" | .alternatives .. => "any"

def slotBase (s : Slot) : Wire.Object.Fields := [("name",toJson s.name),("type",toJson s.ty)]

def origins (s : Slot) : Wire.Object.Fields :=
  s.origins.toList.map fun r => (relation r,toJson r.roots)

def slotRows (s : Slot) : Wire.Object.Fields := slotBase s ++ (s.brand.toList.map fun t => ("brand",toJson t)) ++ origins s

theorem slot (s : Slot) : Promises.slot s = Json.mkObj (slotRows s) := by
  unfold Promises.slot slotRows origins
  cases b : s.brand <;> cases o : s.origins <;>
    simp only [b,o,Option.toList_none,Option.toList_some,List.map_nil,List.map_cons,List.append_nil,Wire.Object.last] <;> rfl

theorem slot_distinct (s : Slot) : ((slotRows s).map Prod.fst).Nodup := by
  unfold slotRows origins
  cases s.brand <;> cases s.origins <;> simp [slotBase] <;> unfold relation <;> split <;> simp

def live (d : Proc) := (d.args.filter (·.live)).map (·.name)
def slots (d : Proc) := d.args.map Promises.slot

def core (d : Proc) : Wire.Object.Fields :=
  [("parameters",toJson d.params),("slots",toJson (slots d)),("entry",toJson (live d)),
   ("success",toJson d.yes),("refusal",toJson d.no)]

def options (d : Proc) (logical : Option Json) : Rows := [
  ("protocol",if d.capabilities.used then some (toJson d.capabilities) else none),
  ("floatFamily",if d.floatFamily then some (toJson true) else none),
  ("method",if d.isMethod then some (toJson true) else none),
  ("interface",d.interfaceMember.map toJson),
  ("windows",if !d.childWindows.isEmpty then some (toJson d.childWindows) else none),
  ("logical",logical)]

def profile (d : Proc) (logical : Option Json) := core d ++ specified (options d logical)

theorem frame (d : Proc) (logical : Option Json) : Promises.frame d logical = Json.mkObj (profile d logical) := by
  rw [profile,build]
  simp only [options,List.foldl_cons,List.foldl_nil,flag,choose]
  unfold Promises.frame
  dsimp only
  cases logical <;> cases d.interfaceMember <;> rfl

private theorem extract (xs : Rows) {k : String} {v : Json} :
    (k,v) ∈ specified xs ↔ (k,some v) ∈ xs := by
  simp [specified,List.mem_filterMap]
  exact ⟨fun ⟨a,b,m,h,h2⟩ => by subst a; subst b; exact m, fun m => ⟨_,_,m,rfl,rfl⟩⟩

private theorem restrict (xs : Rows) : ((specified xs).map Prod.fst).Sublist (xs.map Prod.fst) := by
  induction xs with
  | nil => simp [specified]
  | cons row xs ih =>
    rcases row with ⟨k,_|v⟩
    · exact ih.cons k
    · exact ih.cons₂ k

theorem distinct (d : Proc) (x : Option Json) : ((profile d x).map Prod.fst).Nodup := by
  rw [profile,List.map_append]
  have sub := (List.Sublist.refl ((core d).map Prod.fst)).append (restrict (options d x))
  exact sub.nodup (by simp [core,options])

theorem offered {d : Proc} : (Promises.frame d x).getObjVal? k = .ok v ↔
    (k,v) ∈ core d ∨ (k,some v) ∈ options d x := by
  rw [frame,Wire.Object.field (distinct d x),profile,List.mem_append,extract]

theorem list [ToJson α] (xs : List α) : read (toJson xs) = .array (xs.map (read ∘ toJson)) := by
  rw [array,read,List.toList_toArray,List.map_map]

theorem text (s : String) : read (toJson s) = .text s := by change read (.str s) = _; rw [read]

theorem ordered {xs ys : List String} (h : Agree (toJson xs) (toJson ys)) : xs = ys := by
  have found := congrArg (List.map fun (v : Value) => match v with | .text s => s | _ => "")
    (Value.array.inj ((list xs).symm.trans (Eq.trans h (list ys))))
  simpa [List.map_map,Function.comp_def,text] using found

theorem core_field {d e : Proc} (eq : Agree (Promises.frame d x) (Promises.frame e y))
    (first : (k,a) ∈ core d) (second : (k,b) ∈ core e) : Agree a b :=
  eq.field (by rw [frame]; apply Wire.Object.valid) (by rw [frame]; apply Wire.Object.valid)
    (offered.mpr (.inl first)) (offered.mpr (.inl second))

structure Exits (d e : Proc) : Prop where
  parameters : d.params = e.params
  entry : live d = live e
  success : d.yes = e.yes
  refusal : d.no = e.no
  slots : (slots d).map read = (slots e).map read

theorem exits {d e : Proc} (ok : Agree (Promises.frame d x) (Promises.frame e y)) : Exits d e := by
  constructor
  · exact ordered (core_field (k := "parameters") ok (by simp [core]) (by simp [core]))
  · exact ordered (core_field (k := "entry") ok (by simp [core]) (by simp [core]))
  · exact ordered (core_field (k := "success") ok (by simp [core]) (by simp [core]))
  · exact ordered (core_field (k := "refusal") ok (by simp [core]) (by simp [core]))
  · have eq : Agree (toJson (slots d)) (toJson (slots e)) := core_field (k := "slots") ok (by simp [core]) (by simp [core])
    rw [Agree,list,list] at eq
    exact Value.array.inj eq

end ViveProofs.Packages.Contracts.Frame
