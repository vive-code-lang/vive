-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Loans
import ViveProofs.Renderer.Views.Operands

/-! A local loan retains its original automatic word throughout the physical call frame. Its captured value is read by the caller and by its immutable callees. -/
namespace ViveProofs.Renderer.Views.Loans
open Vive.Core

open Vive C.Views
open C.Views.Loans
open Analysis.Reachable
variable {w : Worker} {s t : Slots}

def Region (w : Worker) (home : Nat) (labels : List String) :=
  ∀ label ∈ labels, ∀ b, w.fetch label = some b →
    ¬touched w.vars b home ∧ ∀ next ∈ b.targets, next ∈ labels

def Frozen (w : Worker) (home : Nat) (at_ : String) := ∃ labels, at_ ∈ labels ∧ Region w home labels

theorem frozen (ok : stable w k start) : Frozen w k start := by
  unfold stable at ok
  split at ok <;> try contradiction
  rename_i labels trace
  obtain ⟨_,hit,closed⟩ := reachableFromRoots_exact trace
  refine ⟨labels,(hit start).mpr (.root (.head _)),?_⟩
  intro l mem b here
  have same := List.all_eq_true.mp ok l mem
  obtain ⟨_,eq,sites⟩ := closed l mem
  simp [targets,here] at eq
  exact ⟨by simpa [here] using same,eq ▸ sites⟩

structure Bound (w : Worker) (label : String) (s : Slots) (slot home : Nat) (x : UInt64) : Prop where
  local_ : w.params.length ≤ slot
  owns : w.params.length ≤ home
  primary : home < w.vars.length
  live : readWord s home = some x
  held : Frozen w home label

structure Pinned (w : Worker) (label : String) (s : Slots) : Prop where
  bound : ∀ {i home : Nat} {x}, s[i]? = some (some (.loan (some home) x)) → Bound w label s i home x

theorem incoming {i home : Nat} {x : UInt64} (args : Slots) : (inherit args)[i]? ≠ some (some (.loan (some home) x)) := by
  intro got
  simp only [inherit,Array.getElem?_map] at got
  obtain ⟨a,_,eq⟩ := Option.map_eq_some.mp got
  obtain ⟨v,_,collected⟩ := Option.map_eq_some.mp eq
  cases v <;> cases collected

theorem initial (w : Worker) (label : String) (args : Slots) :
    Pinned w label (inherit args ++ Array.replicate w.locals.length none) := by
  constructor
  intro i k x got
  by_cases before : i < (inherit args).size
  · rw [Array.getElem?_append_left before] at got
    exact (incoming args got).elim
  · rw [Array.getElem?_append_right (by omega),Array.getElem?_replicate] at got
    split at got <;> cases got

theorem Pinned.deref (h : Pinned w l s) (seen : s[i]? = some (some (.loan home x))) :
    C.Views.deref s i = some x := by
  rw [C.Views.deref,seen]
  cases home
  · rfl
  · exact (h.bound seen).live

theorem Pinned.actual (h : Pinned w l s) (i : Nat) : Call.actual s i = s[i]? := by
  unfold Call.actual
  split
  · rename_i k x eq
    rw [(h.bound eq).live,eq]
    rfl
  · rfl

variable (fetch : w.fetch label = some b) (next : dst ∈ b.targets)
include fetch next

theorem carry (old : Bound w label s i home x) (same : ¬touched w.vars b home → t[home]? = s[home]?) :
    Bound w dst t i home x := by
  obtain ⟨region,where_,frozen⟩ := old.held
  obtain ⟨safe,edge⟩ := frozen label where_ b fetch
  refine ⟨old.local_,old.owns,old.primary,?_,⟨region,edge dst next,frozen⟩⟩
  simpa [readWord,same safe] using old.live

theorem stay (pins : Pinned w label s) : Pinned w dst s :=
  ⟨fun seen => carry fetch next (pins.bound seen) (fun _ => rfl)⟩

theorem update (pins : Pinned w label s) (change_ : touched w.vars b k) {v : C.Views.Value}
    (capture_ : ∀ home x, v = .loan (some home) x → Bound w dst (s.set! k (some v)) k home x) :
    Pinned w dst (s.set! k (some v)) := by
  constructor
  intro i home x seen
  by_cases same : k = i
  · subst i
    have bound : k < s.size := by simpa using (Array.getElem?_eq_some_iff.mp seen).1
    exact capture_ _ _ (by simpa [bound] using seen)
  · have prev := pins.bound (i := i) (home := home) (x := x) (by simpa [same] using seen)
    apply carry fetch next prev
    intro safe
    have apart : k ≠ home := fun h => safe (h ▸ change_)
    simp [apart]

theorem changed (pins : Pinned w label s) (safe : anchored w b) (action : Update w.vars s b t) : Pinned w dst t := by
  cases action with
  | compound bound =>
    constructor
    intro i home x seen
    rcases bound i with kept | ⟨_,_,⟨_,hit⟩ | ⟨_,hit,_⟩⟩
    · apply carry fetch next (pins.bound (kept ▸ seen))
      intro no
      exact (bound home).resolve_right fun h => no (List.contains_iff_mem.mpr h.1)
    all_goals rw [hit] at seen; cases seen
  | same => exact stay fetch next pins
  | word loc put =>
    obtain ⟨i,_,number,_,rfl⟩ := storedSlot put
    have change_ : touched w.vars b i := by
      unfold touched
      split <;> first | contradiction | simp [loc,number]
    exact update fetch next pins change_ (by simp)
  | view dst => exact update fetch next pins (by simp [touched,dst]) (by simp)
  | ref cap =>
    obtain ⟨i,j,x,which,src,v,_,rfl⟩ := captured cap
    simp only [anchored,which,src,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at safe
    refine update fetch next pins (by simp [touched,which]) ?_
    intro home y eq
    cases eq
    obtain ⟨⟨⟨a,c⟩,diff⟩,lock⟩ := safe
    have goal := frozen lock
    simp only [Block.targets,List.mem_singleton] at next
    exact ⟨a,c,word_bound src,by simpa [readWord,diff] using v,next.symm ▸ goal⟩

end ViveProofs.Renderer.Views.Loans
