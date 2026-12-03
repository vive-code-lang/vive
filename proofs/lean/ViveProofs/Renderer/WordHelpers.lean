-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC
import Vive.Core.Native.ScalarC.Group

/-! Each helper call in an inspected worker has a definition with its
    complete identifier in the same emitted translation unit. -/
namespace ViveProofs.Renderer.WordHelpers
open Vive.C.Scalar
open WordHelper (Key Kind candidate collect references body Matches)
open Vive.Core.Native
variable {name : String} {w : Kind} {ts : Tokens}

theorem add_mem (uses : List Key) (ref : Option Key) (k : Key) :
    k ∈ WordHelper.add uses ref ↔ k ∈ uses ∨ ref = some k := by
  cases ref with
  | none => simp [WordHelper.add]
  | some r =>
    by_cases old : r ∈ uses
    · simp only [WordHelper.add,old,if_true,Option.some.injEq]
      exact ⟨Or.inl,fun h => h.elim id (fun eq => eq ▸ old)⟩
    · simp [WordHelper.add,old,or_comm,eq_comm]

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

def Calls (ts : Tokens) (name : String) (w : Kind) :=
  Kind.parse? name = some w ∧ ∃ left right, body ts = left ++ .name name :: .symbol "(" :: right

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
  · rintro ⟨ok,pre,rest,eq⟩
    exact ⟨pre,_,_,eq,by simp [candidate,ok]⟩

def Uses (text name : String) (w : Kind) (lex := Lexer.functionTokens) :=
  ∃ ts, lex text = some ts ∧ Calls ts name w

theorem worker_iff (parsed : Parser.parseWorker text = some worker) :
    Uses text name w ↔ (name,w) ∈ worker.helpers := by
  obtain ⟨ts,hit,eq⟩ := Parser.helper_references parsed
  rw [eq,references_iff]
  simp only [Uses,hit,Option.some.injEq,exists_eq_left']

theorem image (img : ScalarC.Image p root sym u family) (site : Uses img.definition.text name w) :
    ∃ text ∈ u.declarations, Matches name w text := by
  exact img.helpers.find ((worker_iff img.definition.parsed).mp site)

theorem group (g : ScalarC.Group.Image p root sym u notes extra) (selected : f ∈ g.members)
    (site : Uses f.definition.text name w) : ∃ text ∈ u.declarations, Matches name w text := by
  exact (g.helpers _ selected).find ((worker_iff f.definition.parsed).mp site)

end ViveProofs.Renderer.WordHelpers
