-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Resolve
import Vive.Core.Reference.ObjectCodec.Edit
import Vive.Core.Reference.ObjectCodec.Memory

namespace Vive.Core.Reference.ObjectCodec
open Interleaving (valid)
open Interleaving.Objects (scale)
variable {rs : List Record} {outer target : Ty} {s : ObjectShape} {pr : ObjectShape.Projection} {route : Route}
variable {m : Memory} {v : ByteView} {i j : Nat} {root : Value} {r : Resolution rs outer target pr s route}

/-- A formed field view retains both the declared path and the
    logical value of its enclosing element at this observation. -/
structure Focus (r : Resolution rs outer target pr s route) (m : Memory) (v : ByteView) (i : Nat) (root : Value) : Prop where
  layout : aligned pr.parent
  region : valid m (scale v pr.parent.layout.size)
  value : ValueAt pr.parent m v i root

theorem Resolution.bounds (r : Resolution rs outer target pr s route) (ok : aligned pr.parent) :
    pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size := by
  have room := (r.position.form ok).2
  cases ar : route.array
  · simpa [Route.shape, ar, r.count ar, r.layout] using room
  · simp only [Route.shape, ar, ↓reduceIte] at room
    rw [ObjectShape.layout] at room
    simpa only [r.layout] using room

theorem Focus.window (focus : Focus r m v i root) :
    valid m (scale (projection pr v i) s.layout.size) := by
  have n := r.bounds focus.layout
  have cap := room focus.region focus.value.1
  refine ⟨focus.region.1, ?_, focus.region.2.2⟩
  simp only [projection, scale, r.layout]
  omega

theorem Resolution.address (r : Resolution rs outer target pr s route) (v : ByteView) (i j : Nat) :
    address s (projection pr v i) j = address pr.parent v i + (pr.offset + j * pr.layout.size) := by
  simp [ObjectCodec.address, projection, r.layout, Nat.add_assoc]

/-- Every element of the projected view is the very value obtained
    by looking up the named field and its optional array index. -/
theorem Focus.element (h : Focus r m v i root) (hit : j < pr.count) :
    ∃ item, readFields root (route.indices j) = .ok item ∧ ValueAt s m (projection pr v i) j item := by
  obtain ⟨item, at_, stored⟩ := (r.element hit).load h.value.2
  refine ⟨item, at_, hit, ?_⟩
  rw [r.address]
  exact stored

/-- A further projection from one selected element retains the
    intermediate value and composes its independently declared route. -/
theorem Focus.nested {child : Resolution rs target t pr' s' path} (h : Focus r m v i root) (hit : j < pr.count) :
    ∃ item, readFields root (route.indices j) = .ok item ∧ Focus child m (projection pr v i) j item := by
  have same : pr'.parent = s := Except.ok.inj (child.source.symm.trans r.destination)
  obtain ⟨item, read, placed⟩ := h.element hit
  refine ⟨item, read, ?_, ?_, ?_⟩
  · rw [same]; exact ((r.element hit).form h.layout).1
  · rw [same]; exact h.window
  · rwa [same]

theorem Focus.read (h : Focus r m v i root) (src : readByteView slots input = .ok (projection pr v i))
    (idx : readArg slots arg = .ok index) (hit : index.toNat < pr.count) :
    ∃ item, readFields root (route.indices index.toNat) = .ok item ∧
      runOp policy slots m (.object (.read dst input arg s)) = .ok ⟨true,slots.set! dst (some item),m⟩ := by
  obtain ⟨item, name, found⟩ := h.element hit
  exact ⟨item, name, (reading ((r.element hit).form h.layout).1 h.window src idx).mpr (.inl ⟨item, found, rfl⟩)⟩

def rewritten (s : ObjectShape) (m : Memory) (v : ByteView) (index : Nat) (item : Value) :=
  let data := writeObject s m.regions[v.region]! (address s v index) item
  {m with regions := v.region.set m.regions data}

theorem Writing.eq (h : Writing s m v i slots item out) (fit : i < v.length ∧ v.external) (legal : aligned s)
    (live : valid m (scale v s.layout.size)) (payload : Writable s item) :
    out = ⟨true,slots,rewritten s m v i item⟩ := by
  simp only [Writing, fit, ↓reduceIte] at h
  obtain ⟨_, update, rfl⟩ := h
  rw [←(encode_iff legal payload (room live fit.1)).mpr update]
  rfl

theorem rewritten_region (has : v.region.valid m.regions) (ext : v.external) :
    (rewritten s m v i item).regions[v.region]! = writeObject s m.regions[v.region]! (address s v i) item := by
  exact ByteRegion.set_self has ext _

private theorem write_step (h : Focus r m v i root) (view : readByteView slots input = .ok (projection pr v i))
    (idx : readArg slots arg = .ok index) (hit : index.toNat < pr.count)
    (value : liveAt slots src = .ok item) (ext : v.external) (form : Writable s item) :
    runOp policy slots m (.object (.write input arg src s)) =
      .ok ⟨true,slots,rewritten s m (projection pr v i) index.toNat item⟩ := by
  have kind := ((r.element hit).form h.layout).1
  apply (writing kind h.window view idx value form).mpr
  have ok : index.toNat < (projection pr v i).length := hit
  rw [Writing, if_pos (show _ ∧ (projection pr v i).external from ⟨ok,ext⟩)]
  exact ⟨_, pattern_write kind form (room h.window ok), rfl⟩

theorem rewritten_extent (has : ByteRegion.valid m.regions k) :
    (rewritten s m q j item).regions[k]!.size = m.regions[k]!.size := by
  by_cases eq : k = q.region
  · subst k
    by_cases ext : q.external
    · rw [rewritten_region has ext,Backing.object_extent]
    · simp only [rewritten,ByteRegion.set_readonly ext]
  · simp only [rewritten,ByteRegion.set_other eq]

theorem rewritten_valid (h : valid m v) : valid (rewritten s m q j item) v := by
  refine ⟨by simpa [rewritten] using h.1,?_,h.2.2⟩
  rw [rewritten_extent h.1]
  exact h.2.1

/-- Updating the bytes of one selected element is equivalent to
    replacing its logical member and rewriting the enclosing value. -/
theorem Focus.replaced (h : Focus r m v i root) (hit : j < pr.count) (ext : v.external) (form : Representable s item) :
    ∃ next, replace root (route.indices j) item = some next ∧
      rewritten s m (projection pr v i) j item = rewritten pr.parent m v i next ∧
      Focus r (rewritten pr.parent m v i next) v i next := by
  have fits := room h.region h.value.1
  obtain ⟨next, change_, same, read⟩ := (r.element hit).replaced h.layout fits h.value.2 form
  have update : rewritten s m (projection pr v i) j item = rewritten pr.parent m v i next := by
    unfold rewritten
    rw [r.address, same]
    rfl
  have valid := rewritten_valid (s := pr.parent) (q := v) (j := i) (item := next) h.region
  refine ⟨next,change_,update,h.layout,valid,h.value.1,?_⟩
  apply representation h.layout (room valid h.value.1)
  change readObject pr.parent (rewritten pr.parent m v i next).regions[v.region]! _ = some next
  rw [rewritten_region (v := v) h.region.1 ext, same]
  exact read

/-- A physical store into a projected element has exactly the same
    effect as replacing its logical member and writing the complete
    parent. The projected descriptor remains usable after the edit. -/
theorem Focus.write (h : Focus r m v i root) (view : readByteView slots input = .ok (projection pr v i))
    (idx : readArg slots arg = .ok index) (hit : index.toNat < pr.count)
    (value : liveAt slots src = .ok item) (ext : v.external) (form : Representable s item) :
    ∃ next, replace root (route.indices index.toNat) item = some next ∧
      runOp policy slots m (.object (.write input arg src s)) = .ok ⟨true,slots,rewritten pr.parent m v i next⟩ ∧
      Focus r (rewritten pr.parent m v i next) v i next := by
  obtain ⟨next,repl,update,focus⟩ := h.replaced hit ext form
  exact ⟨next,repl,update ▸ write_step h view idx hit value ext form.raw,focus⟩

/-- Reading through the same descriptor after a member store
    returns the stored value. -/
theorem Focus.reused (h : Focus r m v i root) (view : readByteView slots input = .ok (projection pr v i))
    (idx : readArg slots arg = .ok index) (hit : index.toNat < pr.count)
    (value : liveAt slots src = .ok item) (ext : v.external) (form : Representable s item) :
    ∃ next, runOp policy slots m (.object (.write input arg src s)) = .ok ⟨true,slots,next⟩ ∧
      runOp policy slots next (.object (.read dst input arg s)) = .ok ⟨true,slots.set! dst (some item),next⟩ := by
  obtain ⟨_, changed, put, focus⟩ := h.write (policy := policy) view idx hit value ext form
  obtain ⟨_, key, get⟩ := focus.read (policy := policy) (dst := dst) view idx hit
  cases Except.ok.inj (key.symm.trans (replace_get changed))
  exact ⟨_, put, get⟩

end Vive.Core.Reference.ObjectCodec
