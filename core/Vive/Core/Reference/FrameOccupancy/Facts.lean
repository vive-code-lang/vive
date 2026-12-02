-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Layout

/-! Reference values and physical slot facts across ordinary calls. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check

/-- One resident in a directly held or borrowed collection. -/
def resident (storage : Value) (i : Nat) : Option Value :=
  match storage with
  | .record fields | .reference (.record fields) => fields[i]?
  | .buffer _ cells | .reference (.buffer _ cells) => cells[i]?
  | .slice cells lo hi => (cells.toSubarray lo hi)[i]?
  | .indexed _ cells | .reference (.indexed _ cells) => cells[i]?.join
  | _ => none

/-- A nonempty chain of successful field, slice and resident projections.
    Reference represents a loan by its target value. -/
inductive Projection : Value → Value → Prop where
  | place (read : readPlace #[some parent] 0 path = .ok v) : Projection parent (.reference v)
  | cell (read : resident parent index = some v) : Projection parent (.reference v)
  | slice {s : Slots} {src dst : Nat} (input : s[src]! = some parent)
      (opened : runOp policy s memory (.openSlice dst src first count) = .ok out)
      (success : out.ok = true) (value : out.slots[dst]! = some (.slice xs lo hi)) :
      Projection parent (.slice xs lo hi)
  | trans (outer : Projection parent mid) (inner : Projection mid child) : Projection parent child

/-- Facts are relative to the original entry arguments of the current activation. -/
inductive Fact where
  | unknown | vacant | live | bytes
  | possible (ty : Layout)
  | data (ty : Layout)
  | input (position : Nat) (shape : Layout)
  | loan (root : Nat) (shape : Layout)
  deriving DecidableEq, Inhabited, Repr

def Fact.present : Fact → Option Bool
  | .unknown | .possible _ => none | .vacant => some false | _ => some true

def Fact.Holds (records : List Record) (args : Slots) (v : Option Value) : Fact → Prop
  | .unknown => True
  | .vacant => v = none
  | .live => v.isSome = true
  | .bytes => ∃ view, v = some (.byteView view)
  | .possible shape => ∀ x, v = some x → Shaped records shape x
  | .data shape => ∃ x, v = some x ∧ Shaped records shape x
  | .input j shape => v = args[j]! ∧ ∃ x, v = some x ∧ Shaped records shape x
  | .loan j shape => ∃ root child, args[j]! = some root ∧ v = some child ∧ Projection root child ∧ Shaped records shape child

theorem Fact.occupied {f : Fact} (seen : f.Holds records args v) (known : f.present = some b) :
    v.isSome = b := by
  cases f <;> simp [Fact.Holds,Fact.present] at seen known
  all_goals subst b
  case vacant => simp [seen]
  case live => exact seen
  case bytes => obtain ⟨_,rfl⟩ := seen; rfl
  case data => obtain ⟨_,rfl,_⟩ := seen; rfl
  case input => obtain ⟨_,_,rfl,_⟩ := seen; rfl
  case loan => obtain ⟨_,_,_,rfl,_⟩ := seen; rfl

def Fact.store : Layout → Fact
  | .value => .live
  | .bytes => .bytes
  | shape => .data shape

theorem Fact.store_present (shape : Layout) : (Fact.store shape).present = some true := by
  cases shape <;> rfl

theorem Fact.stored (shaped : Shaped records shape v) :
    (Fact.store shape).Holds records args (some v) := by
  cases shape
  case value => rfl
  case bytes => cases shaped; exact ⟨_,rfl⟩
  all_goals exact ⟨v,rfl,shaped⟩

def Fact.kind : Fact → Option Layout
  | .input _ shape | .loan _ shape | .data shape => some shape
  | .bytes => some .bytes
  | .live => some .value
  | _ => none

def Fact.fits (a : Fact) (shape : Layout) : Prop :=
  shape = .value ∧ a.present = some true ∨ a.kind = some shape

instance (a : Fact) (shape : Layout) : Decidable (a.fits shape) := by
  unfold Fact.fits; infer_instance

theorem Fact.shaped {a : Fact} (held : a.Holds records args v) (h : a.fits shape) :
    ∃ x, v = some x ∧ Shaped records shape x := by
  rcases h with ⟨rfl,live⟩ | kind
  · obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (Fact.occupied held live)
    exact ⟨x,hx,.value⟩
  · cases a <;> simp only [Fact.kind, reduceCtorEq, Option.some.injEq] at kind <;> subst shape
    case live =>
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp held
      exact ⟨x,hx,.value⟩
    case bytes => obtain ⟨v,hv⟩ := held; exact ⟨_,hv,.bytes⟩
    case data => exact held
    case input => exact held.2
    case loan => obtain ⟨_,y,_,hv,_,ok⟩ := held; exact ⟨y,hv,ok⟩
def Fact.borrow (shape : Layout) : Fact → Fact
  | .input j _ | .loan j _ => .loan j shape
  | _ => Fact.store shape

theorem Fact.project {f : Fact} (seen : f.Holds records args (some parent)) (path : Projection parent child)
    (typed : Shaped records shape child) :
    (f.borrow shape).Holds records args (some child) := by
  cases f <;> try exact Fact.stored typed
  · exact ⟨parent, child, seen.1.symm, rfl, path, typed⟩
  · obtain ⟨root,_,input,same,earlier,_⟩ := seen
    cases same
    exact ⟨root,child,input,rfl,earlier.trans path,typed⟩

abbrev Facts := Array Fact

def Fact.implies (a b : Fact) : Prop :=
  a = b ∨ match b with
    | .unknown => True
    | .live => a.present = some true
    | .data k => a.fits k
    | .possible k => a = .vacant ∨ a.fits k
    | _ => False

instance (a b : Fact) : Decidable (a.implies b) := by
  cases b <;> unfold Fact.implies <;> infer_instance

theorem Fact.weaker (held : Fact.Holds records args v a) (fits : a.implies b) : b.Holds records args v := by
  rcases fits with rfl | weaker
  · exact held
  cases b <;> try contradiction
  case unknown => trivial
  case live => exact Fact.occupied held weaker
  case data => exact Fact.shaped held weaker
  case possible =>
    intro y same
    rcases weaker with rfl | valid
    · rw [same] at held; contradiction
    obtain ⟨x,present,typed⟩ := Fact.shaped held valid
    exact Option.some.inj (present.symm.trans same) ▸ typed

def Refines (a b : Facts) : Prop :=
  a.size = b.size ∧ ∀ j : Fin b.size, a[j.val]!.implies b[j.val]!

instance (a b : Facts) : Decidable (Refines a b) := by unfold Refines; infer_instance

structure Matches (records : List Record) (args : Slots) (facts : Facts) (s : Slots) : Prop where
  size : facts.size = s.size
  slot : ∀ i : Nat, facts[i]!.Holds records args s[i]!

theorem Matches.weaken (h : Matches records args a s) (checked : Refines a b) : Matches records args b s := by
  refine ⟨checked.1.symm.trans h.size, fun i => ?_⟩
  by_cases inside : i < b.size
  · exact Fact.weaker (h.slot i) (checked.2 ⟨i,inside⟩)
  · rw [getElem!_neg b i inside]; trivial

theorem Matches.put (h : Matches records args a s) (i : Nat) (observed : Fact.Holds records args v f) :
    Matches records args (a.set! i f) (s.set! i v) := by
  refine ⟨by simp [Array.set!_eq_setIfInBounds,h.size], fun j => ?_⟩
  have old := h.slot j
  simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds,h.size] at old ⊢
  split <;> try exact old
  split <;> first | exact observed | trivial

theorem source_slot (read : liveAt s i = .ok v) : s[i]! = some v := by
  rw [CallInventory.value_eq_join]
  unfold liveAt at read
  split at read <;> cases read; assumption

theorem place_read (read : readPlace s i path = .ok v) :
    ∃ root, s[i]! = some root ∧ Projection root (.reference v) := by
  obtain ⟨_,rootRead,fields⟩ := Result.bind_ok read
  obtain ⟨root,live,selected⟩ := Result.bind_ok rootRead
  refine ⟨root,source_slot live,.place (path := path) ?_⟩
  unfold readPlace
  rw [← fields]
  change ((do let parent ← liveAt #[some root] 0; _) >>= _) = _
  simp [liveAt,bind,Except.bind,selected]

theorem resident_read (ran : runOp policy s mem (.borrowCell dst src index) = .ok out) :
    (out.ok = false ∧ out.slots = s) ∨
    ∃ root i v, s[src]! = some root ∧ resident root i = some v ∧ out.ok = true ∧
      out.slots = s.set! dst (some (.reference v)) := by
  obtain ⟨i,_,next⟩ := Result.bind_ok ran
  obtain ⟨root,read,done⟩ := Result.bind_ok next
  have selected : (match resident root i.toNat with
      | some v => Effect.mk true (s.set! dst (some (.reference v))) mem
      | _ => ⟨false,s,mem⟩) = out := by
    dsimp only at done
    split at done <;> try contradiction
    all_goals simp only [resident, bind, Except.bind, pure, Except.pure] at done ⊢
    all_goals split <;> simp_all only [Except.ok.injEq]
  cases atIndex : resident root i.toNat with
  | none => simp [atIndex] at selected; cases selected; exact .inl ⟨rfl,rfl⟩
  | some v =>
    simp [atIndex] at selected
    cases selected
    exact .inr ⟨root,i.toNat,v,source_slot read,atIndex,rfl,rfl⟩

def clear (initial : Facts) (indices : List Nat) : Facts :=
  indices.foldl (fun f i => f.set! i .vacant) initial

theorem Matches.clear (seen : Matches records args a s) (xs : List Nat) :
    Matches records args (clear a xs) (moveArgs s xs) := by
  induction xs generalizing a s with
  | nil => exact seen
  | cons x xs ih => exact ih (seen.put x (f := .vacant) rfl)


structure Edges where
  yes : Facts
  no : Option Facts := none

def Edges.observed (records : List Record) (args : Slots) (out : Effect) (edges : Edges) : Prop :=
  if out.ok then Matches records args edges.yes out.slots
  else ∃ a, edges.no = some a ∧ Matches records args a out.slots

end Vive.Core.Reference.FrameOccupancy.Composition
