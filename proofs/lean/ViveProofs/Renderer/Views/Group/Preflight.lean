-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Checks

/-! C tests the required windows. The native transfer proof supplies
    the bounds of any omitted prefix from its tested sibling. Thus
    the short-circuit expression selects precisely the dispatch or
    preflight refusal of the original machine. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Call (Site Route)
variable {p : Checked} {texts : List String} {f : Member p texts} {g : Endpoint p}
variable {site : Site} {xs : List Nat} {ws : List CallWindow} {yes no : Nat}
variable {s : Reference.Slots} {m : Memory} {c : C.Views.Slots}
variable (b : Bridge f g site xs ws yes no)
variable (st : FrameStore f.worker m s c) (ready : Windows s xs ws)

private def fitsAt (s : Slots) (a : Argument) := ∀ w, a.window = some (w,true) → Transfers.fits s a.slot w

include st ready in
private theorem one (hit : (a,r) ∈ b.plan.zip b.routes) :
    let get := C.Views.lookup f.worker.vars c
    Defined get (tests a r) ∧ (Clear get (tests a r) ↔ fitsAt s a) := by
  obtain ⟨j,pos,_,binding⟩ := paired b hit
  have scope := binding.2.2.2.2.2.2
  cases left : a.window with
  | none => simp [tests,left,Defined,Clear,fitsAt]
  | some win =>
    obtain ⟨w,test⟩ := win
    cases test
    · simp [tests,left,Defined,Clear,fitsAt]
    cases right : r.window with
    | none => simp [left,right,window] at scope
    | some lit =>
      rw [left,right] at scope
      obtain ⟨_,scope⟩ := scope
      obtain ⟨v,i,n,view,off,len⟩ := values b ready pos left
      obtain ⟨d,found,_,enc,_⟩ := st.binding view scope.1
      have terms := testWindow (sizeField found) (st.arg off scope.2.1) (st.arg len scope.2.2)
      rw [enc.length] at terms
      simpa [tests,left,right,fitsAt,Transfers.fits,view,off,len] using terms

include st ready in
theorem checked :
    let get := C.Views.lookup f.worker.vars c
    ∃ flag, site.rejected get = some flag ∧ (flag = false ↔ Transfers.Guards s b.plan) := by
  let get := C.Views.lookup f.worker.vars c
  have defined : Defined get site.tests := by
    intro e mem
    rw [b.guards] at mem
    obtain ⟨⟨a,r⟩,member,h⟩ := List.mem_flatMap.mp mem
    exact (one b st ready member).1 e h
  obtain ⟨flag,v,no⟩ := rejection defined
  refine ⟨flag,v,no.trans ?_⟩
  rw [b.guards]
  constructor
  · intro clear a at_
    obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp at_
    obtain ⟨r,rt,_⟩ := partner b pos
    have pair := List.mem_of_getElem? (indexed b pos rt)
    apply (one b st ready pair).2.mp
    intro e h
    exact clear _ (List.mem_flatMap.mpr ⟨(a,r),pair,h⟩)
  · intro fit e mem
    obtain ⟨⟨a,r⟩,pair,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,pos,_⟩ := paired b pair
    exact (one b st ready pair).2.mpr (fit a (List.mem_of_getElem? pos)) _ h

include st ready in
theorem preflight :
    let get := C.Views.lookup f.worker.vars c
    (site.rejected get = some true ∧ prepareCall s xs ws = .ok none) ∨
    (site.rejected get = some false ∧ Transfers.Guards s b.plan ∧
      ∃ parents, prepareCall s xs ws = .ok (some (Transfers.enter s b.plan,parents))) := by
  obtain ⟨flag,eval,ok⟩ := checked b st ready
  cases flag
  · have fits := ok.mp rfl
    exact .inr ⟨eval,fits,(b.layout.enter ready.1 ready.2).mp fits⟩
  · have bad := mt ok.mpr (by decide)
    exact .inl ⟨eval,(b.layout.reject ready.1 ready.2).mp bad⟩

end ViveProofs.Renderer.Views.Group
