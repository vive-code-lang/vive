-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Output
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

variable (allow : bounded p j.cap)

include a b span at_ more allow in
theorem commit (host : C.ByteIO.Host) (got : (answer c j src m i).result = some v) :
    ∃ dst_, Passage find Packed.portable (p.commit host j m.regions i v).steps
      (arrived c s ks (item p src m i t) m.regions v) dst_ ∧
      After p w s ks j src dst (i+1) (p.commit host j m.regions i v).result dst_ := by
  let u := receive (item p src m i t) v
  have cap_ := present c a got
  cases ok : v.ok
  · simp only [Plan.commit,arrived,branch,ok,Bool.not_false,Bool.false_eq_true,if_true,if_false]
    exact ⟨_,.done,.failure u (show_ cap_)⟩
  · simp only [Plan.commit,arrived,branch,ok,Bool.not_true,Bool.false_eq_true,if_true,if_false]
    have aligned := equivalent c (Core.CopyBytes.value_fits ..) (accesses a) allow got
    have put := storeStep (ks:=ks) (t:=u) (x:=v.value) c a b span more at_.written rfl
    rw [aligned]
    by_cases fit : fits (c.route.bound p) v.value
    · rw [if_pos fit,if_pos fit] at put
      rw [if_pos fit,output b span more]
      let end_ := {u with written := u.written + p.target.bytes.toUInt64}
      have at' : Cursor p end_ (i+1) :=
        ⟨rfl,by simp [end_,u,receive,prepare,item,at_.written,b.nextWrite]⟩
      have path := put.then_ ((advanceWritten c a u).then_ (go c.finish.1))
      exact ⟨_,path,.success (span.stores (b.fitsWrite more)) at' rfl (show_ cap_)⟩
    · rw [if_neg fit,if_neg fit] at put
      rw [if_neg fit]
      exact ⟨_,put,.failure u (show_ cap_)⟩

def elem (c : Check find w p) (host : C.ByteIO.Host) (j : Job) (m : Memory) (i : Nat) :=
  c.method.element host j m.regions i

include a b span at_ more allow in
theorem iteration (host : C.ByteIO.Host) : ∃ dst_, Passage find Packed.portable (elem c host j m i).steps
    (running p w s ks t m.regions) dst_ ∧ After p w s ks j src dst (i+1) (elem c host j m i).result dst_ := by
  have called_ := called (ks:=ks) c a b span at_ more
  have eq : elem c host j m i = ((answer c j src m i).bind (p.commit host j m.regions i)).charge (p.call+1) := by
    unfold elem Method.element
    rw [input b span more]
    rfl
  rw [eq]
  cases h : (answer c j src m i).result <;> simp only [Timed.bind,Timed.charge,h,Option.elim_none,Option.elim_some] at called_ ⊢
  · exact ⟨_,called_,.undefined⟩
  · obtain ⟨next,path,post⟩ := commit (ks:=ks) c a b span at_ more allow host h
    rw [Nat.add_assoc]
    exact ⟨_,called_.then_ path,post⟩

end ViveProofs.Renderer.Views.Mapping
