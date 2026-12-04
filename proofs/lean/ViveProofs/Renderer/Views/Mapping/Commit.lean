-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Load
import ViveProofs.Renderer.Views.Mapping.Limit
import ViveProofs.Renderer.Views.Mapping.Bound

/-! Process the returned sample. Failed calls and failed bounds
    stop without writing the current field, and successful stores
    continue at the next element. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open Core.Reference (Memory ByteView)
open ByteCopy (Locals board)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable {src dst : ByteView} {m : Memory} {t : Locals} {i : Nat}
variable (c : Check find w p) (a : Inputs w s p j) (b : Bounds p j src dst)
variable (span : Window j src dst m) (at_ : Cursor p t i) (more : i < j.size p)

def written (p : Plan) (dst : ByteView) (m : Memory) (i : Nat) (x : UInt64) :=
  Core.RepeatedStores.writeField dst m (hi p i) x p.target

include b span more in
theorem output (host : C.ByteIO.Host) (v : UInt64) :
    p.save host j m.regions i v = some (written p dst m i v).regions := by
  have fit := b.fitsWrite more
  have represent := offset span.dest (by omega : hi p i ≤ dst.length)
  change C.Views.Packed.store _ _ _ (hi p i).toUInt64 _ _ _ = _
  rw [Packed.store span.dest span.output (by rw [represent]; exact fit),represent]
  rfl

def Shown (p : Plan) (st : Payload) := ∀ v, st.last = some v → Access p v.captured

theorem show_ (passed : Access p v.captured) : Shown p ⟨h,some v⟩ := by
  intro x eq
  cases eq; exact passed

inductive After (p : Plan) (w : Worker) (s : Slots) (ks : List Saved) (j : Job) (src dst : ByteView)
    (i : Nat) : Option (Bool × Payload) → Next → Prop where
  | undefined : After p w s ks j src dst i none .undefined
  | failure (u : Locals) (saved : Shown p st) : After p w s ks j src dst i (some (false,st))
      (point w s ks p.binding.site.no u st.heap)
  | success {m : Memory} (span : Window j src dst m) (at_ : Cursor p u i) (same : st.heap = m.regions) (saved : Shown p st) :
      After p w s ks j src dst i (some (true,st)) (running p w s ks u m.regions)

include a b span at_ more in
private theorem store_ (last : Option Value) (v : Reply) (held : Retained c (receive (item p src m i t last) v) v.value) (fit : fits c.route.limit.bound v.value) :
    let u := receive (item p src m i t last) v
    ∃ t', Cursor p t' (i+1) ∧ Passage find Packed.portable (4*p.target.bytes+1)
      (point w s ks (c.route.label (c.route.writeLane p 0)) u m.regions)
      (running p w s ks t' (written p dst m i v.value).regions) := by
  let u := receive (item p src m i t last) v
  obtain ⟨q,path⟩ := writeField (ks:=ks) c a u held fit span.dest span.output (x:=v.value) (b.fitsWrite more) rfl at_.written
  rw [←b.nextWrite] at path
  let result := committing u (hi p (i+1)) q
  refine ⟨result,⟨rfl,rfl⟩,?_⟩
  rw [Nat.add_comm (4*_) 1]
  exact path.then_ (go c.finish.1)

def result (c : Check find w p) (host : C.ByteIO.Host) (j : Job) (m : Memory) (i : Nat) (v : Reply) :=
  p.commit host j m.regions i c.route.limit.steps v

variable (allow : bounded p j.cap)

include a b span at_ more allow in
theorem commit (host : C.ByteIO.Host) (last : Option Value) (kept : coincides p.source.bytes (wordAt p src m i) last) (got : (answer c j src m i).result = some v) :
    ∃ dst_, Passage find Packed.portable (result c host j m i v).steps
      (arrived c s ks (item p src m i t last) m.regions v) dst_ ∧
      After p w s ks j src dst (i+1) (result c host j m i v).result dst_ := by
  let u := receive (item p src m i t last) v
  have cap_ := present c a got
  cases ok : v.ok
  · simp only [result,Plan.commit,arrived,branch,ok,Bool.not_false,Bool.false_eq_true,if_true,if_false]
    exact ⟨_,.done,.failure u (show_ cap_)⟩
  · have span' := span.stores (x:=v.value) (b.fitsWrite more)
    have guard_ := comparison (ks:=ks) (m:=m.regions) (x:=v.value) c a u rfl
    simp only [result,Plan.commit,arrived,branch,ok,Bool.not_true,Bool.false_eq_true,if_true,if_false]
    have aligned := equivalent c (Core.CopyBytes.value_fits ..) (accesses a) allow got
    rw [aligned]
    unfold checked at guard_
    by_cases fit : fits c.route.limit.bound v.value
    · rw [if_pos fit] at guard_ ⊢
      have held : Retained c u v.value := by
        intro pointer width
        rw [byValue c v got pointer]
        exact kept width
      obtain ⟨t',at',path⟩ := store_ (ks:=ks) c a b span at_ more last v held fit
      rw [output b span more]
      exact ⟨_,guard_.then_ path,.success span' at' rfl (show_ cap_)⟩
    · rw [if_neg fit] at guard_ ⊢
      exact ⟨_,guard_,.failure u (show_ cap_)⟩

def elem (c : Check find w p) (host : C.ByteIO.Host) (j : Job) (m : Memory) (i : Nat) :=
  c.method.element host j m.regions i c.route.limit.steps

include a b span at_ more allow in
theorem iteration (host : C.ByteIO.Host) : ∃ dst_, Passage find Packed.portable (elem c host j m i).steps
    (running p w s ks t m.regions) dst_ ∧ After p w s ks j src dst (i+1) (elem c host j m i).result dst_ := by
  obtain ⟨last,kept,called_⟩ := called (ks:=ks) c a b span at_ more
  have eq : elem c host j m i = ((answer c j src m i).bind (result c host j m i)).charge (p.call+1) := by
    unfold elem Method.element
    rw [input b span more]
    rfl
  rw [eq]
  cases h : (answer c j src m i).result <;> simp only [Timed.bind,Timed.charge,h,Option.elim_none,Option.elim_some] at called_ ⊢
  · exact ⟨_,called_,.undefined⟩
  · obtain ⟨next,path,post⟩ := commit (ks:=ks) c a b span at_ more allow host last kept h
    rw [Nat.add_assoc]
    exact ⟨_,called_.then_ path,post⟩

end ViveProofs.Renderer.Views.Mapping
