-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.LoanSplitProof
import Vive.Core.Reference.Interleaving.Activations
import Vive.Core.Reference.Interleaving.Objects
import Vive.Core.Reference.Interleaving.Windows

namespace Vive.Core.Reference.Interleaving.Hosted

/-- A repeated shared input may enter the physical frame in an
    additional local. It must stay bound to its original descriptor. -/
def incomingSlot? (p : Checked) (q : CheckedProc) (slot : Nat) : Option Nat :=
  if Schedule.descriptor q slot then some slot else
    let n := q.decl.args.length
    if slot < n then none else
      match q.decl.locals[slot-n]?.bind (·.byteSource) with
      | some (.input src) => if Schedule.descriptor q src && q.code.all (Schedule.preserves p q.decl slot) then some src else none
      | _ => none

private theorem saved_entry (stack : Provider.SavedPath p policy (Supply p) root (entrySlots root args) child s ks) :
    ∃ actual, s = entrySlots child actual := by
  cases stack <;> exact ⟨_,rfl⟩

def IncomingSlots (p : Checked) (q : CheckedProc) (s : Slots) :=
  ∀ slot src v, incomingSlot? p q slot = some src → s[slot]! = some (.byteView v) →
    Schedule.descriptor q src ∧ s[src]! = some (.byteView v)

theorem Live.incoming (here : Live source p names policy root args a)
    (safe : Control p names mode) (stable : views p names) : IncomingSlots p a.frame.proc a.frame.slots := by
  intro slot src v chosen value
  unfold incomingSlot? at chosen
  split at chosen
  · cases chosen; exact ⟨by assumption,value⟩
  dsimp only at chosen
  split at chosen
  · contradiction
  split at chosen
  · rename_i copied origin
    split at chosen <;> try contradiction
    rename_i held
    cases chosen
    obtain ⟨source,ok⟩ := Bool.and_eq_true_iff.mp held
    obtain ⟨initial,stack,steps⟩ := here.history
    obtain ⟨actual,rfl⟩ := saved_entry stack
    have len : actual.size = a.frame.proc.decl.args.length := by
      have size := (Provider.History.frame_size steps).symm.trans here.site.typed.1
      simpa [entrySlots,Proc.slots] using size
    have local_ := Path.keeps steps safe stable here.site.known (i := slot) fun site => by
      obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp site
      exact Array.all_eq_true.mp ok _ inside
    rw [CallInventory.value_eq_join,local_,entrySlots_local (by omega),len] at value
    cases key : a.frame.proc.decl.locals[slot-a.frame.proc.decl.args.length]? <;> simp [key] at origin
    rw [key] at value
    change initialLocal actual _ = some (.byteView v) at value
    simp only [initialLocal,origin,Option.bind,initialView] at value
    have seen := (Option.filter_eq_some.mp value).1
    have bound := Ownership.inFrame ((CallInventory.value_eq_join actual _).trans seen)
    refine ⟨source,?_⟩
    rw [CallInventory.value_eq_join,Path.descriptor steps safe stable here.site.known source,entrySlots_arg bound,seen]
  · contradiction

def Windows (xs : List Nat) (ws : List CallWindow) :=
  (∀ w ∈ ws, w.position < xs.length) ∧ (ws.map (·.position)).Nodup

instance (xs ws) : Decidable (Windows xs ws) := by unfold Windows; infer_instance

structure InputRange where
  slot : Nat
  size : Nat
  window? : Option CallWindow
  coordinate : Coordinate

/-- A holder and its element width describe a byte footprint. -/
structure WindowSlot where
  slot : Nat
  size : Nat

/-- Compare a projection with a holder without allocating either key. -/
@[inline] instance : DecidableEq WindowSlot := fun a b =>
  decidable_of_iff (a.slot = b.slot ∧ a.size = b.size) (by cases a; cases b; simp)

def WindowSlot.range (k : WindowSlot) : InputRange := ⟨k.slot,k.size,none,.unknown⟩

def touches (key : WindowSlot) (s : Slots) (r : ByteRegion) (pos : Nat) :=
  ∃ v, s[key.slot]! = some (.byteView v) ∧ covers (v.extent key.size) r pos

@[inline] def InputRange.key (x : InputRange) : WindowSlot := ⟨x.slot,x.size⟩
abbrev InputRange.aligned (x : InputRange) := x.window?.all (·.stride == x.size)

abbrev Roots := InputRange → InputRange → Bool

/-- Distinct inputs inherit the caller's separation. For a repeated
    actual, compare preflight windows or the fields of a common parent. -/
def InputRange.apart (x y : InputRange) (roots : Roots) :=
  x.aligned = true ∧ y.aligned = true ∧
  (x.slot = y.slot ∧ x.size = y.size ∧ (windowsApart x.window? y.window? ∨ x.coordinate.separate y.coordinate) ∨
   x.slot ≠ y.slot ∧ roots x y = true)

instance (x y roots) : Decidable (InputRange.apart x y roots) := by unfold InputRange.apart; infer_instance

abbrev Carrier := Nat → Nat → Option InputRange

def InputRange.hit (a : InputRange) (s : Slots) (region : ByteRegion) (pos : Nat) :=
  ∃ parent x, s[a.slot]! = some (.byteView parent) ∧ Portion s parent x a.window? ∧
    covers (x.extent a.size) region pos ∧ ∃ v, a.coordinate.valid parent.start v ∧ covers v region pos

theorem InputRange.hit.touch {u : InputRange} (hit : u.hit s r pos) (unit : u.aligned) :
    touches u.key s r pos := by
  obtain ⟨parent,_,read,portion,inside,_⟩ := hit
  exact ⟨parent,read,inside.inside (portion.within fun w here => Nat.le_of_eq (by simpa [aligned,here] using unit))⟩

theorem InputRange.entered (ready : Windows xs ws) (prep : prepareCall s xs ws = .ok (some (args,parents)))
    (i : Fin xs.length) (touch : touches ⟨i,n⟩ args r pos) :
    (InputRange.mk xs[i] n (Entry.window ws i) .unknown).hit s r pos := by
  obtain ⟨_,seen,hit⟩ := touch
  obtain ⟨_,source,portion⟩ := Entry.projected prep ready.1 ready.2 i seen
  exact ⟨_,_,source,portion,hit,_,True.intro,hit⟩

def Roots.sound (rule : Roots) (s : Slots) :=
  ∀ a b, a.slot ≠ b.slot → rule a b → ∀ x y, s[a.slot]! = some (.byteView x) → s[b.slot]! = some (.byteView y) →
    Native.Transfers.Separation.Apart (x.extent a.size) (y.extent b.size)

theorem InputRange.apart.excludes (rule : InputRange.apart a b roots)
    (before : Roots.sound roots s) (left : a.hit s region pos) (right : b.hit s region pos) : False := by
  rcases rule with ⟨aUnit,bUnit,⟨same,width,pair⟩ | ⟨different,parents⟩⟩
  · obtain ⟨_,_,xAt,xView,u,_,here,first⟩ := left
    obtain ⟨_,_,yAt,yView,v,_,there,last⟩ := right
    have aw w (h : a.window? = some w) : w.stride = a.size := by simpa [aligned,h] using aUnit
    have bw w (h : b.window? = some w) : w.stride = b.size := by simpa [aligned,h] using bUnit
    rw [same,yAt] at xAt
    cases xAt
    rw [width] at u aw
    rcases pair with windows | fields
    · exact xView.apart yView aw bw windows u v
    · exact Coordinate.apart fields here there first last
  · obtain ⟨_,xAt,x⟩ := left.touch aUnit
    obtain ⟨_,yAt,y⟩ := right.touch bUnit
    exact before a b different parents _ _ xAt yAt region pos x y

def Carrier.supplies (source : Carrier) (s t : Slots) :=
  ∀ slot n src, source slot n = some src → ∀ v r pos, t[slot]! = some (.byteView v) →
    covers (v.extent n) r pos → src.hit s r pos

end Vive.Core.Reference.Interleaving.Hosted
