-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Destruction.Inventory
import Vive.Core.Reference.FrameOccupancy.Guard

namespace Vive.Core.Reference.Ownership

variable {resources : Resources}
open Destruction FrameOccupancy.Composition

/-- Quantities in the actual release log, with opaque tokens identified by
    their family. Container order is relevant to destruction, not to custody. -/
inductive Asset where
  | owner (id : Nat)
  | handle (key : String × Nat)
  | capacity
  deriving DecidableEq

namespace Asset

def units (a : Asset) (inv : Inventory) : Nat :=
  match a with
  | .owner id => inv.owners.count id
  | .handle key => inv.handles.count key
  | .capacity => inv.capacity

def held (a : Asset) (m : Memory) : Nat :=
  match a with
  | .owner id => if id < m.owners then 1 else 0
  | .handle _ => 0
  | .capacity => m.held

def released (a : Asset) (m : Memory) : Nat :=
  match a with
  | .owner id => m.released.toList.count id
  | .handle key => m.hostReleased.toList.count key
  | .capacity => 0

@[simp] theorem empty (a : Asset) : a.units {} = 0 := by cases a <;> rfl

@[simp] theorem combined (a : Asset) : a.units (u.followedBy v) = a.units u + a.units v := by
  cases a <;> simp [units,Inventory.followedBy,List.count_append]

theorem dispose (a : Asset) (funded : inv.capacity ≤ m.held) :
    a.released (inv.apply m) + a.held m = a.released m + a.held (inv.apply m) + a.units inv := by
  cases a <;> simp [held,released,units,Inventory.apply,List.count_append] <;> omega

/-- All witnesses for a value give exactly the same ordered inventory,
    because release can be observed with enough capacity for both witnesses. -/
theorem unique (left : Holds v a) (right : Holds v b) : a = b := by
  let m : Memory := {held := a.capacity + b.capacity}
  have eq := (release_inventory left m).symm.trans (release_inventory right m)
  have ids := congrArg (fun s : Memory => s.released.toList) eq
  have tokens := congrArg (fun s : Memory => s.hostReleased.toList) eq
  have size := congrArg Memory.held eq
  simp [Inventory.apply,m] at ids tokens size
  have eqs : a.capacity = b.capacity := by omega
  cases a; cases b; cases ids; cases tokens; cases eqs; rfl

noncomputable def value (a : Asset) (v : Value) := a.units (inventory_exists v).choose

theorem account (a : Asset) (h : Holds v inv) : a.value v = a.units inv :=
  congrArg a.units (unique (inventory_exists v).choose_spec h)

noncomputable def slot (a : Asset) (v : Option Value) : Nat := v.elim 0 a.value
noncomputable def frame (a : Asset) (xs : Slots) := weight a.slot xs.toList

@[simp] theorem none (a : Asset) : a.slot .none = 0 := rfl
@[simp] theorem some (a : Asset) : a.slot (.some v) = a.value v := rfl

private theorem gather (a : Asset) (xs : List (Value × Inventory)) (u : Inventory)
    (sound : ∀ e ∈ xs, Holds e.1 e.2) :
    a.units (collect xs u) = a.units u + weight a.value (xs.map Prod.fst) := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    change a.units ((collect xs u).followedBy x.2) = _
    rw [combined,ih (fun e he => sound e (.tail _ he))]
    simp only [List.map_cons,weight.cons,account _ (sound x (.head _))]
    omega

theorem amount (a : Asset) (v : Value) :
    a.value v = a.units (localInventory v) + weight a.value (children v) := by
  obtain ⟨t,h⟩ := inventory_exists v
  rw [account a h]
  cases h with
  | node _ xs order each => rw [gather _ _ _ each,order]

def quota (a : Asset) (n : Nat) : Nat := if a = .capacity then n else 0

private theorem unit_cap (a : Asset) (n : Nat) : a.units ⟨[],[],n⟩ = a.quota n := by
  cases a <;> simp [units,quota]

@[simp] theorem word (a : Asset) (n : UInt64) : a.value (.word n) = 0 := by
  rw [amount]; exact empty a
@[simp] theorem octet (a : Asset) (n : UInt8) : a.value (.octet n) = 0 := by
  rw [amount]; exact empty a
@[simp] theorem fp (a : Asset) (bits : IEEE.Raw p) : a.value (.fp p bits) = 0 := by
  rw [amount]; exact empty a
@[simp] theorem bytes (a : Asset) (v : ByteView) : a.value (.byteView v) = 0 := by
  rw [amount]; exact empty a
@[simp] theorem reference (a : Asset) (v : Value) : a.value (.reference v) = 0 := by
  rw [amount]; exact empty a
@[simp] theorem slice (a : Asset) (xs : Array Value) (lo hi : Nat) : a.value (.slice xs lo hi) = 0 := by
  rw [amount]; exact empty a
@[simp] theorem span (a : Asset) (xs : Subarray UInt64) : a.value (.span xs) = 0 := by
  rw [amount]; exact empty a

@[simp] theorem owned {id : Nat} (a : Asset) (xs : Array UInt64) :
    a.value (.owner id xs) = a.quota xs.size + if a = .owner id then 1 else 0 := by
  rw [amount]
  cases a <;> simp [localInventory,units,children,quota,List.count_cons]
  split <;> split <;> omega

@[simp] theorem record (a : Asset) (xs : List Value) :
    a.value (.record xs) = weight a.value xs := by
  rw [amount]; simp [children,localInventory]

@[simp] theorem buffer (a : Asset) (xs : Array Value) :
    a.value (.buffer n xs) = a.quota n + weight a.value xs.toList := by
  rw [amount]; simp [children,localInventory,unit_cap]

theorem filter (a : Asset) (xs : List (Option Value)) :
    weight a.value (xs.filterMap id) = weight a.slot xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

@[simp] theorem indexed (a : Asset) (xs : Slots) :
    a.value (.indexed n xs) = a.quota xs.size + a.frame xs := by
  rw [amount]; simp [children,localInventory,unit_cap,filter,frame]

@[simp] theorem compact (a : Asset) (c : Compaction Value) :
    a.value (.compact n c) = a.quota n + weight a.value c.contents := by
  rw [amount]; simp [children,localInventory,unit_cap]

theorem set (a : Asset) (xs : Slots) (hit : i < xs.size) (v : Option Value) :
    a.frame (xs.set! i v) + a.slot xs[i]! = a.frame xs + a.slot v := by
  exact weight.set a.slot (by rw [getElem!_pos xs i hit,getElem?_pos xs i hit]) v

theorem insert (a : Asset) {s : Slots} (vacant : s[i]? = .some .none) (v : Value) :
    a.frame (s.set! i (.some v)) = a.frame s + a.value v := by
  simpa [Asset.frame] using weight.set a.slot vacant (.some v)

theorem remove (a : Asset) {s : Slots} (held : s[i]?.join = .some v) :
    a.frame (s.set! i .none) + a.value v = a.frame s := by
  simpa [Asset.frame] using weight.set a.slot (occupiedCells.full held) .none

theorem bounded (a : Asset) {s : Slots} (h : i < s.size) : a.slot s[i]! ≤ a.frame s := by
  have removed := a.set s h .none
  simp only [none, Nat.add_zero] at removed
  omega

theorem replace (a : Asset) {s : Slots} (same : a.slot s[i]! = a.slot v) :
    a.frame (s.set! i v) = a.frame s := by
  by_cases h : i < s.size
  · have := a.set s h v; omega
  · simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,h]

theorem set_pair (a : Asset) {s : Slots} (l : i < s.size) (r : j < s.size) (diff : i ≠ j) (u v : Option Value) :
    a.frame ((s.set! i u).set! j v) + a.slot s[i]! + a.slot s[j]! = a.frame s + a.slot u + a.slot v := by
  have one := a.set s l u
  have two := a.set (s.set! i u) (i := j) (by simpa [Array.set!_eq_setIfInBounds] using r) v
  rw [Slots.set_other diff] at two
  omega

theorem pair (a : Asset) {s : Slots} (l : i < s.size) (r : j < s.size) (diff : i ≠ j)
    (balanced : a.slot s[i]! + a.slot s[j]! = a.slot u + a.slot v) :
    a.frame ((s.set! i u).set! j v) = a.frame s := by
  have := a.set_pair l r diff u v
  omega

end Asset

private theorem product_empty (a : Asset) (shape : Shaped rs (.product ts) v)
    (empty : ∀ t ∈ ts, ∀ u, Shaped rs (layout rs t) u → a.value u = 0) : a.value v = 0 := by
  cases shape with
  | @product _ vs len items =>
    rw [Asset.record]; apply weight.zero
    intro x hit
    obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp hit
    have member := List.getElem_mem (l := ts.zip vs) (show i < (ts.zip vs).length by simp [len,inside])
    rw [List.getElem_zip,eq] at member
    exact empty _ (List.getElem_mem (by omega)) _ (items _ _ member)

private theorem arrayItem_empty (a : Asset) (t : Ty) (shape : Shaped rs (layout rs t) v)
    (empty : ∀ u, Shaped rs (layout rs (arrayItem t)) u → a.value u = 0) : a.value v = 0 := by
  fun_induction arrayItem t generalizing v
  · rename_i n t ih
    apply product_empty a shape
    intro ty hit x sub
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hit
    exact ih sub empty
  · rw [arrayItem.eq_2 _ (by assumption)] at empty
    exact empty _ shape

private theorem nonOwning_value (a : Asset) (shape : Shaped rs k v) (known : nonOwning rs fuel k) : a.value v = 0 := by
  induction fuel generalizing k v with
  | zero => cases shape <;> first | contradiction | simp
  | succ n ih =>
    cases shape <;> try contradiction
    case product ts vs len items =>
      apply product_empty a (.product len items)
      intro t hit u sub
      exact arrayItem_empty a t sub (fun _ h => ih h (List.all_eq_true.mp known t hit))
    case choice chosen fields =>
      have h := ih fields (List.all_eq_true.mp known _ (List.mem_of_getElem? chosen))
      simpa only [Asset.record,weight.cons,Asset.word,Nat.zero_add] using h
    all_goals simp

theorem plain_array (plain : (ObjectShape.scalar t).bytePlain) :
    disposable rs (.data (layout rs (.array n t))) := by
  simp only [disposable,layout,nonOwning,List.all_eq_true,List.mem_replicate]
  rintro elem ⟨_,rfl⟩
  cases elem <;> simp only [ObjectShape.bytePlain] at plain <;> try contradiction
  all_goals simp only [arrayItem,layout,Layout.integer,nonOwning]
  split <;> simp only [nonOwning]

theorem omitted [Resources] (a : Asset) (present : Fact.Holds rs args v fact)
    (plain : disposable rs fact) : a.slot v = 0 := by
  cases fact <;> try contradiction
  case vacant => rw [present]; rfl
  case bytes => obtain ⟨_,rfl,_⟩ := present; simp
  case possible =>
    cases v
    · rfl
    · exact nonOwning_value a (present _ rfl) plain
  case data =>
    obtain ⟨_,rfl,typed⟩ := present
    exact nonOwning_value a typed plain
  case input =>
    obtain ⟨_,_,rfl,typed⟩ := present
    exact nonOwning_value a typed plain
  case loan =>
    obtain ⟨_,rfl,typed,_⟩ := present
    exact nonOwning_value a typed plain

theorem inFrame {s : Slots} {i : Nat} (hit : s[i]! = some v) : i < s.size :=
  (Array.getElem?_eq_some_iff.mp (Slots.present.mp hit)).1

theorem within {s : Slots} {i : Nat} (seen : Matches rs args f s) (h : disposable rs f[i]!) : i < s.size := by
  rw [← seen.size]
  apply Classical.byContradiction; intro outside
  rw [getElem!_neg f i outside] at h
  contradiction

/-- A slot can receive a new payload when overwriting it loses zero assets. -/
def Room (s : Slots) (i : Nat) := i < s.size ∧ ∀ a : Asset, a.slot s[i]! = 0

theorem room (seen : Matches rs args row s) (ok : disposable rs row[i]!) : Room s i :=
  ⟨within seen ok,fun a => omitted a (seen.slot i) ok⟩

/-- Physical room suffices for a transfer even when the nominal
    destination type can hold assets. -/
def Ports (rs : List Record) (row : Facts) (s : Slots) : Op → Prop
  | .alloc d _ | .fromWords d _ | .init d _ | .sinit d _ | .borrow d .. | .borrowCell d .. => Room s d
  | .clear d => ∀ a : Asset, a.slot s[d]! = 0
  | .move src dst => src ≠ dst ∧ Room s dst
  | .pack dst ids | .inject dst _ ids => ids.Nodup ∧ Room s dst
  | .unpack src ids | .caseOf src _ ids _ => (src::ids).Nodup ∧ ∀ i ∈ ids, Room s i
  | op => safeOp rs row op

theorem checked_ports (seen : Matches rs args row s) (guard : safeOp rs row op) : Ports rs row s op := by
  cases op <;> first | exact guard | exact room seen guard | skip
  case clear => exact (room seen guard).2
  case move =>
    obtain ⟨apart,clean⟩ := Bool.and_eq_true_iff.mp guard
    exact ⟨bne_iff_ne.mp apart,room seen clean⟩
  all_goals
    obtain ⟨uniq,clean⟩ := Bool.and_eq_true_iff.mp guard
    refine ⟨of_decide_eq_true uniq,?_⟩
    first | exact room seen clean | exact fun i hit => room seen (List.all_eq_true.mp clean i hit)

/-- Counts before and after a transfer include assets outside the active
    frame when it suspends. The allocator issues exactly one ID per owner. -/
def Balance (before : Asset → Nat) (m : Memory) (after : Asset → Nat) (n : Memory) :=
  m.owners ≤ n.owners ∧ ∀ a, before a + a.released m + a.held n = after a + a.released n + a.held m

theorem Balance.trans (first : Balance s m t n) (second : Balance t n u o) : Balance s m u o := by
  refine ⟨Nat.le_trans first.1 second.1, fun a => ?_⟩
  have := first.2 a; have := second.2 a; omega

theorem Balance.funded (step : Balance s m t n) (enough : s .capacity ≤ m.held) : t .capacity ≤ n.held := by
  have h := step.2 .capacity
  simp only [Asset.held,Asset.released] at h
  omega

def Step (s : Slots) (m : Memory) (out : Effect) :=
  Balance (fun a => a.frame s) m (fun a => a.frame out.slots) out.mem

theorem preserved (same : ∀ a : Asset, a.frame t = a.frame s) :
    Step s m ⟨ok,t,m⟩ := ⟨Nat.le_refl _,fun a => by simp only [same]⟩

theorem unchanged (s : Slots) (m : Memory) : Step s m ⟨ok,s,m⟩ := preserved fun _ => rfl

theorem trivialWrite (seen : Matches rs args row s) (plain : disposable rs row[d]!)
    (fresh : ∀ a : Asset, a.slot v = 0) : Step s m ⟨ok,s.set! d v,m⟩ :=
  preserved fun a => a.replace ((omitted a (seen.slot d) plain).trans (fresh a).symm)

end Vive.Core.Reference.Ownership

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

/-- The checked transfer determines the next abstract frame.
    When its guard holds, the transfer accounts for every asset. -/
structure Handled [Resources] (rs : List Record) (args s : Slots) (m : Memory) (out : Effect) (e : Edges)
    (guard : Prop := Asset.capacity.frame s ≤ m.held) : Prop where
  next : e.observed rs args out
  cost : guard → Ownership.Step s m out

variable {resources : Resources} {guard pre : Prop}

theorem Handled.no (seen : Matches rs args a s) :
    Handled rs args s m ⟨false,s,m⟩ ⟨yes,some a⟩ guard := ⟨⟨_,rfl,seen⟩,fun _ => unchanged _ _⟩

theorem Handled.under (h : Handled rs args s m out edges guard) (f : pre → guard) :
    Handled rs args s m out edges pre := ⟨h.next,fun ok => h.cost (f ok)⟩

end Vive.Core.Reference.FrameOccupancy.Composition
