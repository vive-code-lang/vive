-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Image
import ViveProofs.Renderer.Views.Active

/-! Recover the positional binding for each formal input and the
    original operand values for each window of a typed call. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Call (Site Route)
variable {p : Checked} {texts : List String} {f g : Member p texts}
variable {site : Site} {xs : List Nat} {ws : List CallWindow} {yes no : Nat}
variable {s : Reference.Slots} {w : CallWindow} {j : Nat}

abbrev Windows (s : Slots) (xs : List Nat) (ws : List CallWindow) :=
  (ws.map (·.position)).Nodup ∧ ∀ w ∈ ws, WindowInputs s xs w

theorem windows (typed : Core.Typing.WellTyped p root notes) (state : Typed.Active p root notes policy q input pc s)
    (ins : q.code[pc]? = some (.step (.call n ts xs ws) y z)) : Windows s xs ws := by
  obtain ⟨types,reads⟩ := Typed.local_operands typed state.position.reached ins
  have ok := Typed.windows_ready types reads
  exact ⟨ok.1,((state.physical.retire _).forget.facts (args := #[])).windows ok⟩

variable (b : Bridge f g site xs ws yes no)

theorem size : b.plan.length = g.worker.params.length := by
  have hs := congrArg List.length g.layout.2.1
  rw [List.length_map,List.length_map] at hs
  exact b.layout.size.trans (b.arity.trans hs)

theorem indexed (a : b.plan[j]? = some x) (r : b.routes[j]? = some t) :
    (b.plan.zip b.routes)[j]? = some (x,t) := by
  obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨k,rt⟩ := List.getElem?_eq_some_iff.mp r
  rw [List.getElem?_eq_getElem (by simp;omega),List.getElem_zip,eq,rt]

theorem bound (a : b.plan[j]? = some x) (r : b.routes[j]? = some t) : Binding f g j x t :=
  b.binds.2 ((x,t),j) (List.mem_zipIdx_iff_getElem?.mpr (indexed b a r))

theorem partner (first : b.plan[j]? = some a) : ∃ r, b.routes[j]? = some r ∧ Binding f g j a r := by
  have h := (List.getElem?_eq_some_iff.mp first).1
  rw [b.binds.1] at h
  have hit := List.getElem?_eq_getElem h
  exact ⟨_,hit,bound b first hit⟩

theorem origin (route : b.routes[j]? = some r) : ∃ a, b.plan[j]? = some a ∧ Binding f g j a r := by
  have h := (List.getElem?_eq_some_iff.mp route).1
  rw [←b.binds.1] at h
  have hit := List.getElem?_eq_getElem h
  exact ⟨_,hit,bound b hit route⟩

theorem paired (mem : (a,r) ∈ b.plan.zip b.routes) :
    ∃ (j : Nat), b.plan[j]? = some a ∧ b.routes[j]? = some r ∧ Binding f g j a r := by
  obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨h,get⟩ := List.getElem?_eq_some_iff.mp pos
  rw [List.getElem_zip,Prod.mk.injEq] at get
  simp at h
  have x := (List.getElem?_eq_getElem (show j < b.plan.length by omega)).trans (congrArg some get.1)
  have y := (List.getElem?_eq_getElem (show j < b.routes.length by omega)).trans (congrArg some get.2)
  exact ⟨j,x,y,bound b x y⟩

theorem window_source (at_ : b.plan[j]? = some a) (win : a.window = some (w,guarded)) :
    w ∈ ws ∧ xs[w.position]! = a.slot := by
  obtain ⟨hit,rfl,_⟩ := b.layout.window at_ win
  exact ⟨hit,by simp [List.getElem!_eq_getElem?_getD,(b.layout.place _ _ at_).1]⟩

theorem values (readable : Windows s xs ws) (at_ : b.plan[j]? = some a) (win : a.window = some (w,guarded)) :
    ∃ v i n, readByteView s a.slot = .ok v ∧ readArg s w.start = .ok i ∧ readArg s w.count = .ok n := by
  obtain ⟨hit,place⟩ := window_source b at_ win
  rw [←place]
  exact (readable.2 w hit).2

theorem fits (readable : Windows s xs ws) (guards : Transfers.Guards s b.plan) (at_ : b.plan[j]? = some a)
    (win : a.window = some (w,guarded)) : Transfers.fits s a.slot w := by
  obtain ⟨hit,place⟩ := window_source b at_ win
  rw [←place]
  exact b.layout.allFit guards readable.1 readable.2 w hit

theorem retains (hist : Reference.History p policy g.proc (entrySlots g.proc (Transfers.enter s b.plan)) pc out) :
    Transfers.Holds (Transfers.demands xs b.plan) (Transfers.enter s b.plan) out := by
  apply b.retention.returned g.found _ (Provider.History.lift hist)
  intro k hk
  have use_ : (g.key.1,k) ∈ b.retention.claims := b.retention.seed (List.mem_map_of_mem hk)
  obtain ⟨⟨a,j⟩,place,at_⟩ := List.mem_filterMap.mp hk
  change (if Transfers.Needs xs a j then some j else none) = some k at at_
  have eq : j = k := by split at at_ <;> first | exact Option.some.inj at_ | contradiction
  subst j
  have inside := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp place)).1
  exact ⟨by simpa [Transfers.enter] using inside,use_⟩

end ViveProofs.Renderer.Views.Group
