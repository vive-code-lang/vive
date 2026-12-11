-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Cut
import Vive.Compiler.Correspondence.Lexical.FrameTransfer

/-! Gather the actual arguments of an internal frame. A projected
    byte argument receives its verified subregion, while the other
    places retain the symbolic contents of their corresponding slots. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace FrameTransfer

structure Selection (s : State) (args : List Nat) (ws : List CallWindow) where
  cells : Nat → Cell
  direct : ∀ j, Windows.plain ws j → cells j = s.bank args[j]!
  projected : ∀ w ∈ ws, Subregion.linked s args[w.position]! w (cells w.position)

def select (s : State) (args : List Nat) : (ws : List CallWindow) → (ws.map (·.position)).Nodup →
    Result (Selection s args ws)
  | [],_ => .ok ⟨fun j => s.bank args[j]!,fun _ _ => rfl,by simp⟩
  | w::ws,h => do
    let ⟨v,proof⟩ ← Subregion.narrow s args[w.position]! w
    have ok := List.nodup_cons.mp h
    let rest ← select s args ws ok.2
    let cells := fun j => if j = w.position then v else rest.cells j
    return ⟨cells,by
      intro j miss
      rw [show cells j = rest.cells j from if_neg (Ne.symm (miss w (by simp)))]
      exact rest.direct j (fun _ h => miss _ (List.mem_cons_of_mem _ h)),by
      intro b hit v slots n seen
      rcases List.mem_cons.mp hit with rfl|in_
      · simpa [cells] using proof seen
      · have neq : b.position ≠ w.position := fun e => ok.1 (List.mem_map.mpr ⟨b,in_,e⟩)
        simpa [cells,neq] using rest.projected b in_ seen⟩

private theorem inputs (selected : Selection s args ws) (ok : ready width q args)
    (scope : Windows.shapes ws args.length) (seen : s.Valid v slots width) :
    ∃ actual parents, prepareCall slots args ws = .ok (some (actual,parents)) ∧
      ∀ j, j < args.length → (selected.cells j).holds v actual[j]? := by
  have all (w : CallWindow) (in_ : w ∈ ws) := selected.projected w in_ seen
  obtain ⟨as,parents,prep,slices⟩ := Windows.projects (s := slots) scope (fun w h => by
    obtain ⟨p,_,read,⟨a,b,from_,count,window_⟩,_⟩ := all w h
    refine ⟨p,a,b,read,from_,count,?_⟩
    unfold ByteView.window at window_; split at window_ <;> first | contradiction | omega)
  refine ⟨as,parents,prep,fun j inside => ?_⟩
  by_cases direct : Windows.plain ws j
  · rw [selected.direct j direct,(prepare_plain prep direct).1]
    have fit : args[j] < slots.size := seen.size.symm ▸ ok.1 _ (List.getElem_mem inside)
    simp only [List.getElem?_toArray,List.getElem?_map,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem inside]
    change (s.bank args[j]).holds v (some slots[args[j]]!)
    rw [peek fit]; exact seen.bank _
  simp [Windows.plain] at direct
  obtain ⟨w,hit,rfl⟩ := direct
  obtain ⟨p,c,read,piece,held⟩ := all w hit
  obtain ⟨p',c',root,actual,part⟩ := slices w hit
  rw [readByteView_iff.mp read] at root
  cases Value.byteView.inj (Option.some.inj root)
  cases Windows.child_unique piece part
  rw [Windows.alive actual]
  exact held

def Selection.enter {s : State} {args : List Nat} (a : Selection s args ws) (q : CheckedProc) : State :=
  {s with bank := Bank.ofFn q.decl.slots.length (fun j => if j < args.length then a.cells j else .vacant)}

theorem Selection.prepared (a : Selection s args ws) (ok : ready width q args) (scope : Windows.shapes ws args.length)
    (seen : s.Valid v slots width) :
    ∃ actual parents, prepareCall slots args ws = .ok (some (actual,parents)) ∧
      (a.enter q).Valid v (entrySlots q actual) q.decl.slots.length := by
  obtain ⟨as,parents,prep,held⟩ := inputs a ok scope seen
  have size := prepare_size prep
  refine ⟨as,parents,prep,?_⟩
  rw [entry_vacant_locals ok.2.1]
  refine ⟨seen.facts,?_,by simp [size,ok.2.2],seen.measured⟩
  intro i
  simp only [enter,Bank.ofFn_at]
  by_cases h : i < q.decl.slots.length
  · rw [if_pos h]
    by_cases e : i < args.length
    · rw [if_pos e,Array.getElem?_append_left (by omega)]
      exact held i e
    · have room := ok.2.2
      rw [if_neg e,Array.getElem?_append_right (by omega)]
      simp [Cell.holds,show i-as.size < q.decl.locals.length by omega]
  · rw [if_neg h]; exact True.intro

end FrameTransfer

end Vive.Compiler.Correspondence.Lexical
