-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Tree

/-! Values gathered and returned by a nested scalar call. Any
    word supplied by address is still a word if its callee has
    preserved initialization at each such parameter. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views
open C.Views.Mapping (Target)
variable {s : Slots}

def Present (s : Slots) (i : Nat) := ∃ v : UInt64, readWord s i = some v

private theorem actual {z : UInt64} (read : readWord s i = some z) : s[i]? = some (some (.word z)) := by
  unfold readWord at read
  split at read <;> cases read; assumption

private theorem wordPresent {z : UInt64} (read : s[i]? = some (some (.word z))) : Present s i :=
  ⟨z,by simp [readWord,read]⟩

private theorem passed {r : Call.Route} (simple : r.window = none) (v : readWord s r.slot = some x) :
    r.pass vars s heap = some (some (.word x)) := by
  cases write : r.writes <;> simp [Call.Route.pass,Call.actual,actual v,simple,write]

private theorem entry {j : Nat} {f : α → Option β} {ls : List α} (read : ls.mapM f = some xs) (pos : ls[j]? = some r)
    (v : f r = some x) : xs[j]? = some x := by
  induction ls generalizing xs j with
  | nil => simp at pos
  | cons a as ih =>
    rw [List.mapM_cons] at read
    obtain ⟨b,first,more⟩ := Option.bind_eq_some.mp read
    obtain ⟨tail,seen,full⟩ := Option.bind_eq_some.mp more
    cases Option.some.inj full
    cases j with
    | zero =>
      cases Option.some.inj pos
      exact first.symm.trans v
    | succ k => exact ih (xs:=tail) (j:=k) seen pos

private theorem inherited (k : Target) (got : k.load vars s = some child) (row : k.routes[j]? = some r)
    (here : Present s r.slot) : Present child j := by
  obtain ⟨args,pass,eq⟩ := Option.bind_eq_some.mp got
  cases Option.some.inj eq
  obtain ⟨xs,more,rfl⟩ := Option.map_eq_some'.mp pass
  obtain ⟨v,read⟩ := here
  have mode := k.direct r (List.mem_of_getElem? row)
  have hit := entry more row (passed mode read)
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  apply wordPresent (z:=v)
  simp [C.Views.initial,inherit,Value.inherit,Array.getElem?_append,lt,(List.getElem?_eq_some_iff.mp hit).2]

theorem restore_word (k : Target) (got : k.load vars s = some child) (before : Present s i)
    (ok : ∀ key, Present child key → Present out key) : Present (k.restore s out) i := by
  obtain ⟨v,read⟩ := before
  obtain ⟨live,hold⟩ := Array.getElem?_eq_some_iff.mp (actual read)
  unfold Target.restore Call.restore
  cases hit : k.routes.zipIdx.find? (fun (r,_) => r.slot == i && r.writes) with
  | none =>
    apply wordPresent (z:=v)
    simp [live,hit,hold]
  | some pair =>
    obtain ⟨r,j⟩ := pair
    have mem := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hit)
    have pred := List.find?_some hit
    change (r.slot == i && r.writes) = true at pred
    have at_ : r.slot = i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp pred).1
    have parent : Present s r.slot := at_ ▸ ⟨v,read⟩
    obtain ⟨w,seen⟩ := ok _ (inherited k got mem parent)
    apply wordPresent (z:=w)
    simp [live,hit,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,actual seen]

end ViveProofs.Renderer.Views.Mapping
