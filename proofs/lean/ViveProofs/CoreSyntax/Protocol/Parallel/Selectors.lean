-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Cut
import Vive.Core.Parallel.Grants

/-! An explicit endpoint describes the actual recipient in the
    joined operation. Each global state marker describes the cut
    used by the reference machine for its protocol. -/
namespace ViveProofs.CoreSyntax.Protocol.Parallel
open Vive.Core (Proc Checked CheckedProc)
open Vive.Core.IR (Grants GrantCut)
open Vive.Core.Parallel (Site)
open Vive.Core.Parallel.Grant
open Vive.Std (Library)
open Vive.Std.GrantSyntax (sideName)
open Vive.Std.Primitives (grantCut?)

def Assigned (left : Bool) (worker : Grants) (cut : GrantCut) (word : String) :=
  (word = "@tx" ∧ worker.ends.tx ∧ cut.ends.tx = left) ∨
  (word = "@rx" ∧ worker.ends.rx ∧ cut.ends.rx = left) ∨
  word = "@pub:" ++ sideName cut.publication ∨ word = "@txn:" ++ sideName cut.transaction

theorem accepts_iff : accepts lhs worker cut word ↔ Assigned lhs worker cut word := by
  unfold accepts Assigned
  split
  · cases cut.publication <;> cases cut.transaction <;> simp [sideName]
  · cases cut.publication <;> cases cut.transaction <;> simp [sideName]
  · simp_all

theorem Assigned.only (h : Assigned lhs worker cut word) : word.startsWith "@" := by
  apply (Text.startsWith_iff ..).mpr
  rcases h with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | rfl | rfl <;> exact ⟨_,rfl⟩

def Claims (lhs : Bool) (entry : Grants) (cut : GrantCut) (ws : List String) :=
  ∀ w ∈ ws, Assigned lhs entry cut w

theorem Claims.only (h : Claims s worker cut ws) : Only ws := fun _ m => (h _ m).only

theorem arm_iff : checkArm lhs worker cut ws = .ok () ↔ Claims lhs worker cut ws := by
  have none_ : checkArm lhs worker cut ws = .ok () ↔ ws.find? (!accepts lhs worker cut ·) = none := by
    unfold checkArm
    split <;> simp_all
  rw [none_,List.find?_eq_none]
  simp [Claims,←accepts_iff]

def Both (imports : List Library) (left right : Grants) (cut : GrantCut) (ls rs : List String) :=
  (∃ parsed, Cut imports (ls++rs) parsed) ∧ Claims true left cut ls ∧ Claims false right cut rs

theorem Both.empty : Both imports left right cut [] [] := ⟨⟨none,rfl⟩,by simp [Claims],by simp [Claims]⟩

private theorem only_pair (a : Claims true left cut ls) (b : Claims false right cut rs) : Only (ls++rs) :=
  List.forall_mem_append.mpr ⟨a.only,b.only⟩

theorem pair_iff : checkPair imports left right cut ls rs = .ok () ↔ Both imports left right cut ls rs := by
  have normalized : checkPair imports left right cut ls rs =
      (do let _ ← grantCut? imports (ls++rs); checkArm true left cut ls; checkArm false right cut rs) := by
    unfold checkPair
    cases grantCut? imports (ls++rs) <;> rfl
  rw [normalized,Header.bind_iff]
  constructor
  · rintro ⟨c,parsed,rest⟩
    obtain ⟨_,hl,hr⟩ := Vive.Core.Result.bind_ok rest
    have l := arm_iff.mp hl
    have r := arm_iff.mp hr
    exact ⟨⟨c,(cut_iff (only_pair l r)).mp parsed⟩,l,r⟩
  · rintro ⟨⟨c,parsed⟩,l,r⟩
    exact ⟨c,(cut_iff (only_pair l r)).mpr parsed,Header.bind_iff.mpr ⟨(),arm_iff.mpr l,arm_iff.mpr r⟩⟩

end ViveProofs.CoreSyntax.Protocol.Parallel
