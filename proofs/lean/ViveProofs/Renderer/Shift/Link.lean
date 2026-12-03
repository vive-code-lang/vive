-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC
import Vive.Core.Native.ScalarC.Group
import ViveProofs.Renderer.Shift.Helper

/-! Every shift call in the body of a selected C worker has a checked
    declaration in the same emitted translation unit. This source
    property quantifies over the complete lexical identifier including
    its name prefix, even though inlining itself needs only the width. -/
namespace ViveProofs.Renderer.Shift
open Vive.C.Scalar
open SignedShift (Key width? candidate collect references body Matches Linked)
open Vive.Core.IR (WordWidth)
open Vive.Core.Native
variable {name : String} {w : WordWidth} {ts : Tokens}

theorem add_mem (uses : List Key) (ref : Option Key) (k : Key) :
    k ∈ SignedShift.add uses ref ↔ k ∈ uses ∨ ref = some k := by
  cases ref with
  | none => simp [SignedShift.add]
  | some r =>
    by_cases old : r ∈ uses
    · simp only [SignedShift.add,old,if_true,Option.some.injEq]
      exact ⟨Or.inl,fun h => h.elim id (fun eq => eq ▸ old)⟩
    · simp [SignedShift.add,old,or_comm,eq_comm]

private theorem collect_mem (s : Tokens) (uses : List Key) (k : Key) :
    k ∈ collect s uses ↔ k ∈ uses ∨ ∃ left t rest, s = left ++ t :: rest ∧ candidate t rest = some k := by
  induction s generalizing uses with
  | nil => simp [collect]
  | cons t ts ih =>
    rw [collect,ih,add_mem]
    constructor
    · rintro ((old|here)|⟨left,v,right,more,ok⟩)
      · exact .inl old
      · exact .inr ⟨[],t,ts,rfl,here⟩
      · exact .inr ⟨t::left,v,right,by simp [more],ok⟩
    · rintro (old|⟨left,v,right,more,ok⟩)
      · exact .inl (.inl old)
      cases left with
      | nil => cases more; exact .inl (.inr ok)
      | cons _ tail => exact .inr ⟨tail,v,right,List.cons.inj more |>.2,ok⟩

def Calls (ts : Tokens) (name : String) (w : WordWidth) :=
  width? name = some w ∧ ∃ left right, body ts = left ++ .name name :: .symbol "(" :: right

theorem references_iff : (name,w) ∈ references ts ↔ Calls ts name w := by
  simp only [references,collect_mem,List.not_mem_nil,false_or]
  constructor
  · rintro ⟨pre,t,rest,eq,hit⟩
    unfold candidate at hit
    split at hit
    · obtain ⟨_,small,same⟩ := Option.map_eq_some'.mp hit
      cases same
      exact ⟨small,_,_,eq⟩
    · cases hit
  · rintro ⟨width_,pre,rest,eq⟩
    exact ⟨pre,_,_,eq,by simp [candidate,width_]⟩

def Uses (text name : String) (w : WordWidth) :=
  ∃ ts, Lexer.functionTokens text = some ts ∧ Calls ts name w

theorem worker_iff (parsed : Parser.parseWorker text = some worker) :
    Uses text name w ↔ (name,w) ∈ worker.shifts := by
  obtain ⟨ts,hit,eq⟩ := Parser.shift_references parsed
  rw [eq,references_iff]
  simp only [Uses,hit,Option.some.injEq,exists_eq_left']

def Implements (text name : String) (w : WordWidth) :=
  ∀ (fast : Bool), ∃ f, SignedShift.Parser.read fast name w text = some f ∧
    ∀ x y, f.apply w x y = some (result w x y)

theorem implements (h : Matches name w text) : Implements text name w :=
  fun fast => ⟨_,parsed h fast,helper fast w⟩

theorem image (img : ScalarC.Image p root sym u family) (site : Uses img.definition.text name w) :
    ∃ text ∈ u.declarations, Implements text name w := by
  obtain ⟨text,mem,fn⟩ := img.shifts.find ((worker_iff img.definition.parsed).mp site)
  exact ⟨text,mem,implements fn⟩

theorem group (g : ScalarC.Group.Image p root sym u notes extra) (selected : f ∈ g.members)
    (site : Uses f.definition.text name w) : ∃ text ∈ u.declarations, Implements text name w := by
  obtain ⟨text,mem,fn⟩ := (g.shifts _ selected).find ((worker_iff f.definition.parsed).mp site)
  exact ⟨text,mem,implements fn⟩

end ViveProofs.Renderer.Shift
