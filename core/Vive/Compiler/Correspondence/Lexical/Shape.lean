-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Domain

/-! A copyable value carries a vector of words. A record concatenates
    its fields in declaration order. An outcome selects one vector by
    its tag and pads the unused suffix with zeros. Each legal case has
    a row of scalar domains describing its active and inactive lanes. -/
namespace Vive.Compiler.Correspondence.Lexical
abbrev Packet (α := UInt64) := List α

def Packet.one : Packet α → Option α
  | [x] => some x
  | _ => none

@[simp] theorem Packet.one_map (f : α → β) (xs : Packet α) :
    one (xs.map f) = (one xs).map f := by rcases xs with _ | ⟨x,_ | ⟨y,ys⟩⟩ <;> rfl

def Packet.atom (v : Option α) : Option (Packet α) := v.map ([·])

def Packet.unbox : Option (Packet α) → Option (Option α)
  | none => some none
  | some [w] => some (some w)
  | some _ => none

theorem Packet.unbox_iff : unbox xs = some v ↔ xs = atom v := by
  rcases xs with _ | (_ | ⟨x,_ | ⟨y,ys⟩⟩) <;> cases v <;> simp [unbox,atom]

@[simp] theorem Packet.atom_some (x : α) : atom (some x) = some [x] := rfl
@[simp] theorem Packet.atom_none : atom (none : Option α) = none := rfl
@[simp] theorem Packet.atom_isSome (v : Option α) : (atom v).isSome = v.isSome := by cases v <;> rfl

def Domain.fixed (w : UInt64) : Domain := ⟨w,w,false⟩

@[simp] theorem Domain.fixed_iff : (fixed w).contains x ↔ x = w := by
  simp [between,carrier,fixed,UInt64.le_iff_toNat_le,←UInt64.toNat_inj]; omega

abbrev Row := List Domain

def Row.holds : Row → Packet → Prop
  | [],[] => True
  | d::ds,w::ws => d.contains w ∧ holds ds ws
  | _,_ => False

instance Row.decides : (r : Row) → (ws : Packet) → Decidable (r.holds ws)
  | [],[] => isTrue True.intro
  | d::r,w::ws => @instDecidableAnd (d.contains w) (Row.holds r ws) inferInstance (Row.decides r ws)
  | [],_::_ => isFalse id
  | _::_,[] => isFalse id

theorem raw_words (args : List UInt64) : Row.holds (List.replicate args.length .word) args := by
  induction args <;> simp_all [Row.holds,List.replicate_succ,Domain.contains_word]

theorem Row.size {r : Row} (ok : r.holds ws) : ws.length = r.length := by
  induction r generalizing ws with
  | nil => cases ws <;> first | rfl | cases ok
  | cons d r ih =>
    cases ws with
    | nil => cases ok
    | cons x xs => simpa using ih ok.2

theorem Row.joined {r s : Row} (a : r.holds xs) (b : s.holds ys) : holds (r++s) (xs++ys) := by
  induction r generalizing xs with
  | nil => cases xs <;> first | exact b | cases a
  | cons d r ih =>
    cases xs with
    | nil => cases a
    | cons x t => exact ⟨a.1,ih a.2⟩

theorem Row.split {r s : Row} (a : holds (r++s) ws) : ∃ xs ys, ws = xs++ys ∧ r.holds xs ∧ s.holds ys := by
  induction r generalizing ws with
  | nil => exact ⟨[],ws,rfl,True.intro,a⟩
  | cons d r ih =>
    cases ws with
    | nil => cases a
    | cons x t =>
      obtain ⟨as,bs,rfl,u,v⟩ := ih a.2
      exact ⟨x::as,bs,rfl,⟨a.1,u⟩,v⟩

theorem Row.exact {r : Row} (h : r = List.replicate k (.fixed w)) : r.holds vs ↔ vs = List.replicate k w := by
  subst r
  induction k generalizing vs with
  | zero => cases vs <;> simp [holds]
  | succ n ih => cases vs <;> simp [holds,ih,List.replicate_succ]

structure Shape where
  width : Nat
  rows : List Row
  sized : ∀ r ∈ rows, r.length = width

namespace Shape

def row (r : Row) : Shape := ⟨r.length,[r],by simp⟩
def atom (d : Domain) := row [d]
def unit := row []
def zeros (k : Nat) := row (List.replicate k (.fixed 0))

instance : Inhabited Shape := ⟨unit⟩
instance : Coe Domain Shape := ⟨atom⟩

def contains (shape : Shape) (xs : Packet) := ∃ r ∈ shape.rows, r.holds xs

instance : Decidable (contains shape xs) := by unfold contains; infer_instance

theorem size {s : Shape} (h : s.contains xs) : xs.length = s.width := by
  obtain ⟨r,m,ok⟩ := h
  exact (Row.size ok).trans (s.sized r m)

@[simp] theorem row_iff (r : Row) : (row r).contains ws ↔ r.holds ws := by simp [row,contains]
@[simp] theorem atom_iff : (atom d).contains [w] ↔ d.contains w := by simp [atom,Row.holds]
@[simp] theorem unit_iff : unit.contains xs ↔ xs = [] := by cases xs <;> simp [unit,Row.holds]
@[simp] theorem zeros_iff : (zeros k).contains xs ↔ xs = List.replicate k 0 := by
  rw [zeros,row_iff]; exact Row.exact rfl

def product (a b : Shape) : Shape where
  width := a.width+b.width
  rows := a.rows.flatMap (fun x => b.rows.map (x++·))
  sized := by
    intro r h
    obtain ⟨x,x',y⟩ := List.mem_flatMap.mp h
    obtain ⟨z,z',rfl⟩ := List.mem_map.mp y
    simp only [List.length_append,a.sized x x',b.sized z z']

theorem product_iff : (product a b).contains ws ↔ ∃ x y, ws = x++y ∧ a.contains x ∧ b.contains y := by
  constructor
  · rintro ⟨r,h,ok⟩
    obtain ⟨x,x',y⟩ := List.mem_flatMap.mp h
    obtain ⟨z,z',rfl⟩ := List.mem_map.mp y
    obtain ⟨u,v,rfl,l,r⟩ := Row.split ok
    exact ⟨u,v,rfl,⟨x,x',l⟩,⟨z,z',r⟩⟩
  · rintro ⟨u,v,rfl,⟨x,x',l⟩,⟨z,z',r⟩⟩
    exact ⟨x++z,List.mem_flatMap.mpr ⟨x,x',List.mem_map.mpr ⟨z,z',rfl⟩⟩,Row.joined l r⟩

def fields : List Shape → Shape
  | [] => unit
  | x::xs => x.product (fields xs)

theorem fields_width : (fields xs).width = (xs.map width).sum := by
  induction xs <;> simp_all [fields,unit,row,product]

end Shape

end Vive.Compiler.Correspondence.Lexical
