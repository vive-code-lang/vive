-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Members

/-! Public export closure resolves all requested aliases against the
    same import scope. Work is memoized across module boundaries. -/
namespace ViveProofs.Effects.Package
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)
open ViveProofs.Surface.Rewrite (Ordered Paired)

def enroll (s : Scope) (m : Interface) := {s with modules := s.modules.insert m.origin m}

structure Batch (s : Scope) (ms : Array Interface) (out : Scope) (reports : Array Interface) : Prop where
  modules : Paired (Closed s) ms reports
  registry : out = reports.toList.foldl enroll s

private abbrev State := MProd (Array Interface) (MProd Scope ExportState)

private def visit (s : Scope) (m : Interface) (st : State) : Result (ForInStep State) := do
  let (r,next) ← closeMembers s m st.2.2
  return .yield ⟨st.1.push r,enroll st.2.1 r,next⟩

private theorem stages (s ms) : closeExports s ms = (do
    let out ← forIn ms.toList (⟨#[],s,{}⟩ : State) (visit s)
    return (out.2.1,out.1)) := by
  rw [closeExports,←Array.forIn_toList]
  rfl

def Loaded (s : Scope) (ms : Array Interface) := ∀ m ∈ ms, Known s m

private theorem report {ms : List Interface} {st t : State} (coh : Coherent s)
    (loaded : ∀ m ∈ ms, Known s m) (memo : Memo s st.2.2) (idle : Idle st.2.2)
    (run : forIn ms st (visit s) = .ok t) :
    ∃ xs, Ordered (Closed s) ms xs ∧ t.1.toList = st.1.toList ++ xs ∧ t.2.1 = xs.foldl enroll st.2.1 := by
  induction ms generalizing st with
  | nil => cases run; exact ⟨[],by simp [Ordered],by simp⟩
  | cons m ms ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,step,rest⟩ := bind_ok run
    obtain ⟨⟨r,next⟩,done_,step⟩ := bind_ok step
    cases step
    obtain ⟨closed,valid,ready⟩ := published coh (loaded m (.head _)) memo idle done_
    obtain ⟨xs,order,append,registry⟩ := ih (st := ⟨st.1.push r,enroll st.2.1 r,next⟩)
      (fun _ x => loaded _ (.tail _ x)) valid ready rest
    exact ⟨r::xs,Ordered.cons.mpr ⟨closed,order⟩,by simpa using append,registry⟩

theorem close_exports (coh : Coherent s) (loaded : Loaded s ms) (run : closeExports s ms = .ok (final_,rows)) :
    Batch s ms final_ rows := by
  rw [stages] at run
  obtain ⟨⟨out,registry,cache⟩,visit_,done_⟩ := bind_ok run
  cases done_
  obtain ⟨xs,order,after,fold⟩ := report (st := ⟨#[],s,{}⟩) coh (fun _ h => loaded _ (Array.mem_toList.mp h))
    (empty s).1 (empty s).2 visit_
  change out.toList = xs at after
  rw [←after] at order fold
  exact ⟨by simpa using order.arrays,fold⟩

private theorem complete {ms : List Interface} {st : State} (coh : Coherent s)
    (loaded : ∀ m ∈ ms, Known s m) (memo : Memo s st.2.2) (idle : Idle st.2.2)
    (all : ∀ m ∈ ms, Forwardable s m) : ∃ t, forIn ms st (visit s) = .ok t := by
  induction ms generalizing st with
  | nil => exact ⟨_,rfl⟩
  | cons m ms ih =>
    have owner := loaded m (.head _)
    obtain ⟨r,next,done_⟩ := (all _ (.head _)).publish coh owner memo idle
    obtain ⟨_,valid,ready⟩ := published coh owner memo idle done_
    let after : State := ⟨st.1.push r,enroll st.2.1 r,next⟩
    have step : visit s m st = .ok (.yield after) := by rw [visit,done_]; rfl
    obtain ⟨t,run⟩ := ih (st := after) (fun _ x => loaded _ (.tail _ x)) valid ready (fun _ x => all _ (.tail _ x))
    exact ⟨t,by rw [List.forIn_cons,step]; exact run⟩

theorem close_exports_iff (coh : Coherent s) (loaded : Loaded s modules) :
    (closeExports s modules).isOk ↔ ∀ m ∈ modules, Forwardable s m := by
  constructor
  · intro yes
    cases run : closeExports s modules with
    | error e => rw [run] at yes; cases yes
    | ok pair =>
      obtain ⟨_,_⟩ := pair
      intro m hm
      obtain ⟨_,_,closed⟩ := (close_exports coh loaded run).modules.mem_left hm
      exact closed.ready
  · intro all
    obtain ⟨t,run⟩ := complete (st := ⟨#[],s,{}⟩) coh (fun _ h => loaded _ (Array.mem_toList.mp h))
      (empty s).1 (empty s).2 (fun _ h => all _ (Array.mem_toList.mp h))
    rw [stages,run]; rfl

theorem prepared_scope (scope : Scope) (mods : Array Interface) (coh : Coherent scope) (distinct : (mods.toList.map Interface.origin).Nodup)
    (local_ : Bool) :
    let s := mods.foldl (fun s m => s.add m local_) scope
    Coherent s ∧ Loaded s mods := by
  rw [←Array.foldl_toList]
  exact ⟨coh.group _ _,fun _ mem => known_group _ distinct (Array.mem_toList.mpr mem)⟩

end ViveProofs.Effects.Package
