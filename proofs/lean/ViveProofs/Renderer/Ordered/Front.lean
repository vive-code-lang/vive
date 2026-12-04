-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Checks

/-! The preheader has two defined outcomes. Failure goes to the
    ordinary header. Success fixes the trip count and retains the
    two values used to compute it. Its only write is to the private
    count object. -/
namespace ViveProofs.Renderer.Ordered
open Vive.C.Scalar Vive.C.Scalar.Ordered
open Renderer.Motion (Ready Hidden get cell Same)
open Renderer.Words (number)
open Vive.C.Scalar.Motion (Need)
variable {a : Address} {r : Front} {view : Scoped.View} {keys : List Place} {n : Need}
variable {s t u : Store} {c : Clock} {x y len : UInt64}

structure Seed (c : Clock) (a : Address) (s : Store) (x y len : UInt64) : Prop where
  count : (ascent c.cmp c.stride).count? x.toNat y.toNat = some len.toNat
  laps : s (a c.laps) = some (cell len)
  index : s (a c.index) = some (cell x)
  limit : c.limit.eval (get a s) = some (number y)

abbrev Started (c : Clock) (a : Address) (s : Store) := ∃ x y len, Seed c a s x y len

theorem Seed.keep (seed : Seed c a s x y len) (same : Same a s t c.state) : Seed c a t x y len := by
  obtain ⟨laps,tail⟩ := List.forall_mem_cons.mp same
  obtain ⟨index,limit⟩ := List.forall_mem_cons.mp tail
  exact ⟨seed.count,laps.trans seed.laps,index.trans seed.index,(Motion.expression limit).trans seed.limit⟩

abbrev Path (a : Address) (back : String) (ops : List Action) (s : Store) (flag : Bool) (t : Store) :=
  ∀ k, execute a ops k (State.enter [] s) = if flag then k (State.enter [] t) else some ⟨back,t⟩

private theorem stop (x : Path a back ops s false t) : Path a back (ops ++ ys) s false t := by
  intro k; rw [execute_append,x]; rfl

private theorem combine (x : Path a back ops s true t) (y : Path a back ys t flag u) :
    Path a back (ops ++ ys) s flag u := by
  intro k; rw [execute_append,x,if_pos rfl,y]

def Reached (r : Front) (view : Scoped.View) (keys : List Place) (n : Need) (body : List Action) (s : Store) (extra : Store → Prop) :=
  ∃ t, view.cut t = view.cut s ∧ Ready keys n view.inner t ∧
    (Path view.inner r.fallback body s false t ∨ Started r.clock view.inner t ∧ extra t ∧ Path view.inner r.fallback body s true t)

private theorem run_count {seed bound : UInt64} (initial : s (view.inner r.clock.index) = some (cell seed))
    (stop_ : WordInput (get view.inner s) r.clock.limit bound) (k : Continuation) : execute view.inner r.count k (State.enter [] s) =
      match (ascent r.clock.cmp r.clock.stride).count? seed.toNat bound.toNat with
      | none => some ⟨r.fallback,s⟩
      | some m => ((State.enter [] s).write view.inner (.outer r.clock.laps) m).bind k := by
  simpa only [Clock.spec,Forward.Spec.cmp,Clock.cmp] using
    execute_count (k:=k) (addr:=view.inner) (s:=State.enter [] s) (a:=seed) (b:=bound) r.forward r.terms (place initial) stop_

private theorem counted (ok : Permits r keys view.inner n) (hidden : Hidden view keys) (live : Ready keys n view.inner s) :
    Reached r view keys n r.count s (fun t => Same view.inner s t n.cells) := by
  obtain ⟨step,pos,free,idx,term,_⟩ := ok
  obtain ⟨seed,initial⟩ := live.2.inputs _ idx
  obtain ⟨bound,stop_⟩ := usable term live.2.inputs
  have run := run_count initial stop_
  cases hit : (ascent r.clock.cmp r.clock.stride).count? seed.toNat bound.toNat with
  | none =>
    exact ⟨s,rfl,live,.inl (fun k => by rw [run,hit];rfl)⟩
  | some m =>
    let len := m.toUInt64
    have size : len.toNat = m := by simp [len,UInt64.toNat_ofNat,Nat.mod_eq_of_lt (count_fits hit step)]
    let mem := put s (view.inner r.clock.laps) (cell len)
    obtain ⟨_,reserved⟩ := live.1 _ pos
    have written : (State.enter [] s).write view.inner (.outer r.clock.laps) m = some (State.enter [] mem) := by
      simpa only [size] using Motion.wrote reserved len
    have stable : Same view.inner s mem n.cells := detached free
    have kept : mem (view.inner r.clock.index) = some (cell seed) :=
      (stable _ (List.mem_append_left _ idx)).trans initial
    have dependencies : Same view.inner s mem (Vive.C.Scalar.Motion.sources r.clock.limit) :=
      fun p hp => stable p (List.mem_append_left _ (term.2 hp))
    have first : Started r.clock view.inner mem :=
      ⟨seed,bound,len,by rwa [size],by simp [mem,put],kept,(Motion.expression dependencies).trans stop_.2⟩
    refine ⟨mem,Scoped.hidden _ _ (hidden _ pos),update live free len,.inr ⟨first,stable,?_⟩⟩
    intro k; simp only [run,hit,written,Option.bind,↓reduceIte]

theorem preflight (ok : Permits r keys view.inner n) (hidden : Hidden view keys) (live : Ready keys n view.inner s) :
    Reached r view keys n r.tests s (Ready keys (n.assume r.guard.before) view.inner) := by
  obtain ⟨pre,post⟩ := ok.2.2.2.2.2
  obtain ⟨pass,equations,h⟩ := guard_checks pre live.2.inputs r.fallback
  cases pass
  · exact ⟨s,rfl,live,.inl (stop h)⟩
  obtain ⟨t,eq,next,check⟩ := counted ok hidden live
  refine ⟨t,eq,next,?_⟩
  rcases check with missed | ⟨start,kept,go⟩
  · exact .inl (combine h (stop missed))
  have stage : Motion.Set view.inner t r.clock.laps := by
    obtain ⟨_,_,_,seed⟩ := start
    exact ⟨_,seed.laps⟩
  obtain ⟨pass,_,tail⟩ := guard_checks post (List.forall_mem_cons.mpr ⟨stage,next.2.inputs⟩) r.fallback
  cases pass
  · exact .inl (combine h (combine go tail))
  · exact .inr ⟨start,assume_ next kept (equations rfl),combine h (combine go tail)⟩

end ViveProofs.Renderer.Ordered
