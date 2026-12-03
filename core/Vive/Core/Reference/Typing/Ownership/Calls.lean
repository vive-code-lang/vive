-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Frame
import Vive.Core.Reference.FrameOccupancy.Moving

/-! Repeated actual positions may share scalar or byte views. Their
    held and returned payloads have zero asset count, so gathering and
    ordered restoration preserve ownership even on aliased calls. -/
namespace Vive.Core.Reference.Typed
open Typing Ownership

variable {r : Resources}

theorem Payload.unowned (h : Payload rs t b v) (light : Inert rs t) (a : Asset) : a.slot v = 0 := by
  cases v with
  | none => rfl
  | some v => exact light.value a v (h.typed v rfl)

private theorem position_bound (use : Holds f i b) : i < f.size := by
  cases b
  · exact (Array.getElem?_eq_some_iff.mp use).1
  · obtain ⟨_,hit,_⟩ := use
    exact (Array.getElem?_eq_some_iff.mp hit).1

private theorem containing (h : Realizes g f s) (target : g.callee name = some d)
    (app : Application g d [] xs ws) (read : Reads g f (.call name [] xs ws)) : ∀ i ∈ xs, i < s.size := by
  intro i member
  obtain ⟨j,inside,rfl⟩ := List.getElem_of_mem member
  rw [h.size]
  apply position_bound (actual_live target read (getElem?_pos xs j inside) (getElem?_pos d.args j (by rwa [← app.2.1])))

private def Shared (g : Env) (d : Proc) (arg : Nat × Nat) :=
  Inert g.records (g.ty arg.1) ∧ ∃ slot, d.args[arg.2]? = some slot ∧ Inert g.records slot.ty

private theorem aliases (app : Application g d [] xs ws) :
    xs.zipIdx.Pairwise (fun a b => a.1 ≠ b.1 ∨ Shared g d a) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  have args : xs.length = d.args.length := app.2.1
  have length : (actuals d [] xs ws).length = d.args.length := by simp [actuals,args]
  have li : i < xs.length := by simpa using hi
  have lj : j < xs.length := by simpa using hj
  have fi : i < d.args.length := args ▸ li
  have fj : j < d.args.length := args ▸ lj
  have split_ := List.pairwise_iff_getElem.mp app.2.2.2.2.2.2.2 i j (length.symm ▸ fi) (length.symm ▸ fj) lt
  simp only [actuals,List.getElem_zipIdx,List.getElem_map,List.getElem_zip,
    List.zip_nil_right,Disposal.subst_empty,WindowActual.compatible,Bool.or_eq_true,Bool.and_eq_true] at split_
  simp only [List.getElem_zipIdx,Nat.zero_add]
  by_cases diff : xs[i] = xs[j]
  · right
    have little : Inert g.records d.args[i].ty := by
      rcases split_ with (apart | scalar) | views
      · simp [diff] at apart
      · exact inert_scalar scalar.1
      · exact inert_byteView views.1.1
    have same := (actual_layout (rs := g.records) app (getElem?_pos xs i li) (getElem?_pos d.args i fi)).1
    refine ⟨⟨fun {r} a v h => little.value (r := r) a v ?_⟩,_,getElem?_pos d.args i fi,little⟩
    rwa [← same]
  · exact .inl diff

private theorem gathered_view (app : Application g d [] xs ws) (h : Realizes g f s) (a : Asset)
    (member : j ∈ ws.map (·.position)) : a.slot ((xs.map fun i => s[i]!).toArray)[j]! = 0 := by
  obtain ⟨i,_,hit,_,_,_,byte⟩ := window_type app member
  have inert := h.unowned (inert_byteView byte) a
  rw [CallInventory.value_eq_join,List.getElem?_toArray,List.getElem?_map,hit]
  exact inert

private theorem returned_view (app : Application g d [] xs ws) (h : Parameters g.records d live s) (a : Asset)
    (member : j ∈ ws.map (·.position)) : a.slot s[j]! = 0 := by
  obtain ⟨_,slot,_,hit,_,byte,_⟩ := window_type app member
  simp only [List.zip_nil_right,Disposal.subst_empty] at byte
  exact (h j slot hit).unowned (inert_byteView byte) a

structure Custody (rs : List Record) (d : Proc) (s : Slots) (xs : List Nat)
    (actual : Slots) (parents : List (Nat × ByteView)) : Prop where
  entered : ∀ a : Asset, a.frame actual + a.frame (moveArgs s xs) = a.frame s
  returned : ∀ {r ok slots}, @Parameters r rs d (d.liveOnExit ok) slots → PublicOnly d slots →
    ∀ a : Asset, a.frame (restoreArgs (moveArgs s xs) xs (restoreParents parents slots)) =
      a.frame (moveArgs s xs) + a.frame slots

theorem Realizes.custody (h : Realizes g f s) (target : g.callee name = some d)
    (app : Application g d [] xs ws) (read : Reads g f (.call name [] xs ws))
    (prepared : prepareCall s xs ws = .ok (some (actual,parents))) :
    Custody g.records d s xs actual parents := by
  have inside := containing h target app read
  have distinct := aliases app
  obtain ⟨children,rfl,order,kept⟩ := prepare_views prepared
  constructor
  · intro a
    have before := a.views _ children (fun _ hit => gathered_view app h a (order ▸ hit))
    rw [before.1,Asset.gathered,Nat.add_comm]
    apply a.moveShared s _ inside
    have free : (xs.zipIdx.map Prod.fst).Pairwise (fun i j => i ≠ j ∨ a.slot s[i]! = 0) := by
      apply List.pairwise_map.mpr
      exact distinct.imp fun pair => pair.imp_right (fun light => h.unowned light.1 a)
    simpa using free
  · intro r ok slots typed end_ a
    have restored := a.views slots parents (fun _ hit => returned_view app typed a (List.mem_reverse.mp (kept ▸ hit)))
    have free : xs.zipIdx.Pairwise (fun p q => p.1 ≠ q.1 ∨ a.slot (restoreParents parents slots)[p.2]! = 0) := by
      apply distinct.imp
      intro p q pair
      refine pair.imp_right ?_
      rintro ⟨_,slot,hit,light⟩
      exact (restored.2 _).trans ((typed _ slot hit).unowned light a)
    rw [a.restoreShared s xs _ free inside (fun i past => by
      rw [restored.2 i]
      exact end_ a i (by rwa [← app.2.1])),restored.1]

theorem Active.custody (h : Active p root n policy q input pc s) (typed : WellTyped p root n)
    (concrete : Instantiated p root n) (site : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (found : p.findProc? name = some child) (prepared : prepareCall s xs ws = .ok (some (values,parents))) :
    child.decl.params = [] ∧ Custody p.records child.decl s xs values parents := by
  obtain rfl := concrete h.position.toVisited site
  obtain ⟨shape,read⟩ := local_operands typed h.position.reached site
  obtain ⟨d,target,app⟩ := shape.1
  have callee : (env p q.decl n.plan).callee name = some child.decl := by
    change (p.findProc? name).map (·.decl) = some child.decl
    rw [found]; rfl
  cases Option.some.inj (target.symm.trans callee)
  exact ⟨List.eq_nil_of_length_eq_zero app.1.symm, (h.physical.retire _).custody callee app read prepared⟩

end Vive.Core.Reference.Typed
