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

abbrev Roots := InputRange → InputRange → Bool

/-- Distinct inputs inherit the caller's separation. For a repeated
    actual, compare preflight windows or the fields of a common parent. -/
def InputRange.apart (x y : InputRange) (roots : Roots) :=
  x.window?.all (·.stride == x.size) = true ∧ y.window?.all (·.stride == y.size) = true ∧
  if x.slot = y.slot then x.size = y.size ∧ (windowsApart x.window? y.window? ∨ x.coordinate.separate y.coordinate)
  else roots x y = true

instance (x y roots) : Decidable (InputRange.apart x y roots) := by unfold InputRange.apart; infer_instance

abbrev Carrier := Nat → Nat → Option InputRange

def InputRange.hit (a : InputRange) (s : Slots) (region : ByteRegion) (pos : Nat) :=
  ∃ parent x, s[a.slot]! = some (.byteView parent) ∧ Portion s parent x a.window? ∧
    covers (Objects.scale x a.size) region pos ∧ ∃ v, a.coordinate.valid parent.start v ∧ covers v region pos

def Roots.sound (rule : Roots) (s : Slots) :=
  ∀ a b, a.slot ≠ b.slot → rule a b → ∀ x y, s[a.slot]! = some (.byteView x) → s[b.slot]! = some (.byteView y) →
    Native.Transfers.Separation.Apart (ByteOrigin.extent x a.size) (ByteOrigin.extent y b.size)

theorem InputRange.apart.excludes (rule : InputRange.apart a b roots)
    (before : Roots.sound roots s) (left : a.hit s region pos) (right : b.hit s region pos) : False := by
  obtain ⟨_,_,xAt,xView,u,_,here,first⟩ := left
  obtain ⟨_,_,yAt,yView,v,_,there,last⟩ := right
  obtain ⟨left,right,rule⟩ := rule
  have aw w (h : a.window? = some w) : w.stride = a.size := by simpa [h] using left
  have bw w (h : b.window? = some w) : w.stride = b.size := by simpa [h] using right
  rw [← ByteOrigin.extent_scale] at u v
  split at rule
  next same =>
    rw [same,yAt] at xAt
    cases xAt
    rw [rule.1] at u aw
    rcases rule.2 with windows | fields
    · exact xView.apart yView aw bw windows u v
    · exact Coordinate.apart fields here there first last
  next different =>
    have x := u.inside (xView.within (fun w h => Nat.le_of_eq (aw w h)))
    have y := v.inside (yView.within (fun w h => Nat.le_of_eq (bw w h)))
    exact before a b different rule _ _ xAt yAt region pos x y

def Carrier.supplies (source : Carrier) (s t : Slots) :=
  ∀ slot n src, source slot n = some src → ∀ v r pos, t[slot]! = some (.byteView v) →
    covers (Objects.scale v n) r pos → src.hit s r pos

/-- The result annotation proposes a source. LoanSplit verifies every
    path to success and the final publication to this actual. -/
def granted (p : Checked) (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) : Carrier := fun slot size =>
  let dst := xs.idxOf slot
  let src? := (q.decl.args[dst]?.bind (·.exactRoot?)).bind fun name => q.decl.args.findIdx? (·.name == name)
  let valid := src?.filter fun src => src < xs.length && width p.records q.decl src == size && LoanSplit.lent q xs ws src slot
  valid.map fun src => ⟨xs[src]!,size,Entry.window ws src,.unknown⟩

theorem granted_supplies (windowed : Windows xs ws) (success : child.code[pc]? = some (.ret true))
    (prep : prepareCall s xs ws = .ok (some (args,parents)))
    (body : Provider.History p policy grant child (entrySlots child args) pc ret) :
    (granted p child xs ws).supplies s (restoreArgs (moveArgs s xs) xs (restoreParents parents ret)) := by
  intro slot n src chosen v region pos seen touch
  obtain ⟨j,hit,rfl⟩ := Option.map_eq_some.mp chosen
  have grant := (Option.filter_eq_some.mp hit).2
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at grant
  obtain ⟨u,actual,within⟩ := LoanSplit.returned grant.2 prep grant.1.1 body success v seen
  let i : Fin xs.length := ⟨j, grant.1.1⟩
  obtain ⟨root,source,portion⟩ := Entry.projected prep windowed.1 windowed.2 i actual
  exact ⟨root,u,by simpa [getElem!_pos xs j i.isLt] using source,portion,Objects.narrowed within touch,_,True.intro,touch⟩

end Vive.Core.Reference.Interleaving.Hosted
