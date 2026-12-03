-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Windows.Parent

namespace ViveProofs.Scheduling.Scope.Windows
open Vive.Surface Vive.Surface.Concurrency

/-- The literal start and all interior cuts are compared in the
    declaration environment of the parent. -/
inductive Meets (fn : CheckedFunction) : Option Token → Option Token → Prop where
  | zero : Meets fn none none
  | bound (same : Identical fn x y) : Meets fn (some x) (some y)

/-- The windows form a chain through the parent's lexical locations.
    Each edge advances to the upper endpoint of the current window. -/
inductive Path (fn : CheckedFunction) (root : Token) : Option Token → List Window → Option Token → Prop where
  | end_ : Path fn root x [] x
  | edge (worker : origin fn base = origin fn root) (cut : Meets fn prev lo)
      (next : Path fn root (some hi) ws last) : Path fn root prev ((base,lo,hi)::ws) last

private theorem Joins.path (h : Joins first ws cuts extent)
    (linked : ∀ cut ∈ cuts, Connects fn root cut) : Path fn root (some first) ws (some extent) := by
  induction h with
  | last => exact .end_
  | next _ ih =>
    obtain ⟨⟨worker,cut⟩,rest⟩ := List.forall_mem_cons.mp linked
    exact .edge worker (.bound cut) (ih rest)

theorem Layout.path (h : Layout forward ws p) (checked : Covered types fn setup p) :
    p.forward = forward ∧ Path fn p.root none ws (some p.extent) := by
  cases h with
  | cuts joins => exact ⟨rfl,.edge rfl .zero (joins.path (by simpa using checked.joins))⟩

theorem Partitioned.path (h : Partitioned workers p) (checked : Covered types fn setup p) :
    ∃ windows, Captured workers windows ∧ Path fn p.root none (order p.forward windows) (some p.extent) := by
  cases h with
  | ordered here layout =>
    obtain ⟨dir,path⟩ := layout.path checked
    exact ⟨_,here,by rw [dir]; exact path⟩

theorem Path.roots (h : Path fn base first ws last) (hit : w ∈ ws) : origin fn w.1 = origin fn base := by
  induction h with
  | end_ => cases hit
  | edge worker _ _ ih =>
    rcases List.mem_cons.mp hit with rfl | later
    · exact worker
    · exact ih later

/-- An endpoint value is read once from its lexical location.
    The missing lower endpoint denotes the literal zero. -/
def point (read : Token → Nat) (t : Option Token) := t.elim 0 read

def Resolves (fn : CheckedFunction) (read : Token → Nat) := ∀ x y, Identical fn x y → read x = read y

def Ordered (read : Token → Nat) (ws : List Window) := ∀ w ∈ ws, point read w.2.1 ≤ read w.2.2

def hits (read : Token → Nat) (i : Nat) (w : Window) :=
  decide (point read w.2.1 ≤ i ∧ i < read w.2.2)

variable {read : Token → Nat}

private theorem Meets.point (h : Meets fn x y) (resolved : Resolves fn read) :
    Windows.point read x = Windows.point read y := by
  cases h with
  | zero => rfl
  | bound ok => exact resolved _ _ ok

theorem Path.bounds (h : Path fn root x ws y) (resolved : Resolves fn read) (ok : Ordered read ws) :
    point read x ≤ point read y := by
  induction h with
  | end_ => exact Nat.le_refl _
  | edge _ cut _ ih =>
    obtain ⟨before,after⟩ := List.forall_mem_cons.mp ok
    rw [cut.point resolved]
    exact Nat.le_trans before (ih after)

theorem Path.count (h : Path fn root x ws y) (resolved : Resolves fn read) (ok : Ordered read ws) (i : Nat) :
    ws.countP (hits read i) = if point read x ≤ i ∧ i < point read y then 1 else 0 := by
  induction h with
  | end_ => rw [List.countP_nil]; split <;> omega
  | @edge base prev lo hi ws last _ cut tail ih =>
    obtain ⟨before,after⟩ := List.forall_mem_cons.mp ok
    have forward := tail.bounds resolved after
    rw [List.countP_cons,ih after,cut.point resolved]
    simp only [hits,point,Option.elim_some,decide_eq_true_eq] at *
    split <;> split <;> split <;> omega

/-- Given the checked lexical identities and ordered endpoints,
    each byte below the extent belongs to one worker window.
    Empty windows contain zero positions. This holds for either launch
    direction and for an arbitrary number of children. -/
theorem partitions (h : Partitioned workers p) (checked : Covered types fn setup p) :
    ∃ windows, Captured workers windows ∧
      (∀ w ∈ windows, origin fn w.1 = origin fn p.root) ∧
      ∀ read, Resolves fn read → Ordered read windows → ∀ i,
        windows.countP (hits read i) = if i < read p.extent then 1 else 0 := by
  obtain ⟨windows,all,path⟩ := h.path checked
  refine ⟨windows,all,?_,?_⟩
  · intro w mem
    exact path.roots (by unfold order; split <;> simpa)
  · intro read resolved range i
    have ord : Ordered read (order p.forward windows) := by unfold order; split <;> simpa [Ordered] using range
    have count := path.count resolved ord i
    unfold order at count
    split at count <;> simpa [point] using count

end ViveProofs.Scheduling.Scope.Windows
