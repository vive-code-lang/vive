-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime
import Vive.Core.Reference.ByteOrigin.Measure

namespace Vive.Core.Reference.ByteOrigin
open FrameOccupancy.Composition (Shaped Layout layout)
variable {w : ByteView}

/-- A descriptor may travel inside an aggregate or reference. A slice
    exposes its initialized interval and a compaction cursor its contents. -/
inductive Contains : Value → ByteView → Prop where
  | here : Contains (.byteView v) v
  | ref (inside : Contains item view) : Contains (.reference item) view
  | field (hit : x ∈ fields) (inside : Contains x view) : Contains (.record fields) view
  | buffer (hit : x ∈ entries) (inside : Contains x view) : Contains (.buffer capacity entries) view
  | slice (hit : (entries : Array Value)[i]? = some x) (lo : start ≤ i) (hi : i < stop) (inside : Contains x view) :
      Contains (.slice entries start stop) view
  | indexed (hit : some x ∈ cells) (inside : Contains x view) : Contains (.indexed n cells) view
  | compact (hit : x ∈ (state : Compaction Value).contents) (inside : Contains x view) : Contains (.compact cap state) view

def Present (item : Option Value) (view : ByteView) := ∃ v, item = some v ∧ Contains v view

theorem Present.here (slot : item = some (.byteView v)) : Present item v := ⟨_,slot,.here⟩
theorem Present.spec (h : Present (some v) w) : Contains v w := by
  obtain ⟨_,eq,seen⟩ := h
  cases eq; exact seen

structure Within (parent child : ByteView) : Prop where
  region : child.region = parent.region
  lower : parent.start ≤ child.start
  upper : child.start+child.length ≤ parent.start+parent.length

theorem Within.refl (v : ByteView) : Within v v := ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
theorem Within.then (parent : Within u v) (child : Within v w) : Within u w :=
  ⟨child.region.trans parent.region,Nat.le_trans parent.lower child.lower,Nat.le_trans child.upper parent.upper⟩

theorem Within.backed (part : Within v w) (prior : Interleaving.valid m v) : Interleaving.valid m w := by
  unfold Interleaving.valid at *
  rw [part.region]
  exact ⟨prior.1,Nat.le_trans part.upper prior.2.1,prior.2.2⟩

theorem Within.scale (h : Within v w) (a b : Nat) (pos : 0 < a) (bound : b ≤ a) :
    Within (extent v a) (extent w b) := by
  simp only [extent_scale]
  refine ⟨h.region, h.lower, ?_⟩
  have lower := h.lower
  have upper := h.upper
  change w.start + w.length * b ≤ v.start + v.length * a
  have limit := Nat.mul_le_mul_left w.length bound
  cases a with
  | zero => contradiction
  | succ n =>
    have scaled := Nat.mul_le_mul_right n (show w.length ≤ v.length by omega)
    simp only [Nat.mul_succ] at limit ⊢
    omega

theorem Within.unscaled [Measure] (v : ByteView) (p : Checked) (q : CheckedProc) (i : Nat) :
    Within (span p q i v) v :=
  (Within.refl v).scale _ 1 (positive p q i) (positive p q i)

def Derived (slot : Option Value) (v : ByteView) (w : Nat := 1) :=
  ∃ src, Present slot src ∧ Within (extent src w) v

theorem Derived.same (seen : Present slot v) : Derived slot v := ⟨_, seen, .refl _⟩

theorem Derived.sized (seen : Present slot v) (n : Nat) : Derived slot (extent v n) n := ⟨_, seen, .refl _⟩

theorem Derived.scale (seen : Derived slot v) (a b : Nat) (pos : 0 < a) (bound : b ≤ a) :
    Derived slot (extent v b) a := by
  obtain ⟨src, origin, within⟩ := seen
  exact ⟨src, origin, within.scale a b pos bound⟩

theorem Derived.then (h : Derived slot v n) (subset : Within v w) : Derived slot w n := by
  obtain ⟨src, origin, within⟩ := h
  exact ⟨src, origin, within.then subset⟩

private def edge (rs : List Record) (t : Ty) := ((match t with
  | .named name _ | .host (.record name) => some name
  | _ => none),layout rs t)

private def children (rs : List Record) : Layout → List (Option String × Layout)
  | .reference t | .slice t | .buffer t | .indexed t | .cell t | .arrayPrefix _ t | .cursor t => [edge rs t]
  | .product ts => ts.map (edge rs)
  | .choice tags => tags.map (fun ts => (none,.product ts))
  | _ => []

private partial def discover (rs : List Record) (expanded : List String) (seen : List Layout) (k : Layout) : List Layout :=
  if k ∈ seen then seen else
  (children rs k).foldl (fun group (key,child) =>
    match key with
    | none => discover rs expanded group child
    | some name => if name ∈ expanded then group else discover rs (name::expanded) group child) (k::seen)

private def allowed (rs : List Record) (group : List Layout) : Layout → Bool
  | .value | .bytes | .text => false
  | .reference t | .slice t | .buffer t | .indexed t | .cell t | .arrayPrefix _ t | .cursor t => group.contains (layout rs t)
  | .product ts => ts.all fun t => group.contains (layout rs t)
  | .choice tags => tags.all fun ts => group.contains (.product ts)
  | _ => true

/-- Propose a closed family of layouts without byte views. Each
    nominal recursion can point back into the family. Its membership
    and every child edge are checked before using the result. -/
def detached (rs : List Record) (k : Layout) :=
  let group := discover rs [] [] k
  group.contains k && group.all (allowed rs group)

private theorem without {value : Value} (shaped : Shaped rs k value) {group : List Layout}
    (closed : group.all (allowed rs group)) (on : group.contains k) : ¬Contains value w := by
  have check : ∀ t, group.contains t = true → allowed rs group t := fun _ h => List.all_eq_true.mp closed _ (List.contains_iff_mem.mp h)
  induction shaped with
  | value => have h := check _ on; contradiction
  | text => have h := check _ on; contradiction
  | bytes => have h := check _ on; contradiction
  | @product ts vs len fields ih =>
    intro seen
    cases seen with
    | field hit inner =>
      obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp hit
      have pair := List.getElem_mem (l := ts.zip vs) (show i < (ts.zip vs).length by simp [len,inside])
      rw [List.getElem_zip,eq] at pair
      exact ih _ _ pair (List.all_eq_true.mp (check _ on) _ (List.getElem_mem (by omega))) inner
  | choice tag body ih =>
    intro seen
    cases seen with
    | field hit inner =>
      rcases List.mem_cons.mp hit with eq | field
      · cases eq; cases inner
      · exact ih (List.all_eq_true.mp (check _ on) _ (List.mem_of_getElem? tag)) (.field field inner)
  | reference _ ih => intro seen; cases seen with | ref inside => exact ih (check _ on) inside
  | slice _ _ ih => intro seen; cases seen with | slice hit _ _ inside => exact ih _ (Array.mem_of_getElem? hit) (check _ on) inside
  | buffer _ ih => intro seen; cases seen with | buffer hit inside => exact ih _ hit (check _ on) inside
  | arrayPrefix _ _ ih => intro seen; cases seen with | field hit inside => exact ih _ hit (check _ on) inside
  | indexed _ _ ih => intro seen; cases seen with | indexed hit inside => exact ih _ hit (check _ on) inside
  | cell _ ih => intro seen; cases seen with | buffer hit inside => simp at hit; cases hit; exact ih (check _ on) inside
  | cursor _ ih => intro seen; cases seen with | compact hit inside => exact ih _ hit (check _ on) inside
  | _ => intro seen; cases seen

theorem excludes {value : Value} (shaped : Shaped rs k value) (check : detached rs k) : ¬Contains value w := by
  obtain ⟨on,closed⟩ := Bool.and_eq_true_iff.mp check
  exact without shaped closed on

end Vive.Core.Reference.ByteOrigin
