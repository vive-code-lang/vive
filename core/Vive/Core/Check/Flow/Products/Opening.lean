-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Pack
import Vive.Core.Typing.Positions.Carrier
import Vive.Core.Check.Flow.Access

/-! The source opening check reads the wrapper and assigns fresh
    destinations to its fields, including those in a partition. -/
namespace Vive.Core.Check.Flow.Product
open Typing (Env Roots)
open Result

variable {c : TransferScope} {g : Env} {s : Live} {ids : List Nat} {held : Nat → Bool}

def Opening (c : TransferScope) (s : Live) (src : Nat) (ids : List Nat) :=
  readOpening c.decl s src = .ok () ∧ ∀ i ∈ ids, newValue c.decl c.slot s i = .ok ()

theorem opening {a b : Unit} {allowed : Nat → Result Unit}
    (source : (readOpening c.decl s src >>= fun _ => allowed src) = .ok a)
    (each_ : (ids.forM fun i => allowed i >>= fun _ => newValue c.decl c.slot s i) = .ok b) : Opening c s src ids := by
  obtain ⟨_,h,_⟩ := bind_ok source
  refine ⟨h,fun i mem => ?_⟩
  have one := forM_ok each_ mem
  obtain ⟨_,_,ok⟩ := bind_ok one
  exact ok

private theorem no_replace {s : Live} {i : Nat} (both : Typing.Holds s i true)
    (check : newValue d slot s i = .ok ()) : (slot i).canForget := by
  unfold newValue at check
  split at check
  · assumption
  obtain ⟨v,at_,occ⟩ := both
  have vac := requireState_iff.mp check
  simp only [getElem!_def,at_] at vac
  cases v <;> simp [SlotState.present,Typing.occupied] at occ vac

private theorem descriptor (ok : readOpening d s src = .ok ()) (named : s[src]? = some (.loan roots))
    (mem : j ∈ roots.roots) : Typing.Holds s j true := by
  obtain ⟨_,_,run⟩ := bind_ok ok
  simp only [getElem!_def,named] at run
  have elem := forM_ok run mem
  exact live elem

theorem Matched.opening (h : Matched c g) (sig : Typing.Signature g) (reuse : AccessFacts.Reuse c g) (secure : Typing.Protects g)
    (seen : Typing.ActiveOrigins g s) (ready : Opening c s wrapper ids) (bound : wrapper < g.slots.size)
    (owns : (g.ty wrapper).isLoan = false) (issued : g.roots wrapper = some src) :
    (∀ i ∈ src.roots, Kept s ids i) ∧ s[wrapper]? = some (.loan src) := by
  have at_ := seen wrapper src owns issued (Product.live (readOpening_source ready.1))
  refine ⟨?_,at_⟩
  intro i hit
  have taken := descriptor ready.1 at_ hit
  refine ⟨taken,fun mem => ?_⟩
  obtain ⟨valid,loan⟩ := sig.parent h.indexed bound owns issued hit
  have blocked := secure i valid loan
  exact Bool.noConfusion (blocked.symm.trans (reuse i valid (no_replace taken (ready.2 i mem))))

theorem source_unpack (ran : transfer c pc held s (.unpack src ids) = .ok out) :
    Opening c s src ids ∧ ∃ opened, openPositions c s opened src ids = .ok out.1 := by
  dsimp only [transfer] at ran
  obtain ⟨_,action,post⟩ := bind_ok ran
  cases Except.ok.inj post
  split at action
  all_goals
    obtain ⟨_,source,action⟩ := bind_ok action
    obtain ⟨_,parts,action⟩ := bind_ok action
    obtain ⟨_,_,action⟩ := bind_ok action
    refine ⟨?_,_,action⟩
  · exact ⟨source,fun _ mem => forM_ok parts mem⟩
  exact opening source parts

def Routes (c : TransferScope) (s : Live) (src : Nat) (fields : List Nat) : Roots → Prop
  | .product l r => ∃ xs, pairedMembers c.program c.decl src l r fields = .ok xs
  | o => ∃ xs, nestedPositions c.program c.decl s src o.first fields = .ok xs

theorem routes (raw : (c.slot src).origins = some ns) (got : openPositions c s opened src ids = .ok out) :
    ∃ roots, declaredLoan c.decl ns = .ok roots ∧ Routes c s src ids roots := by
  dsimp only [openPositions] at got
  rw [raw] at got
  obtain ⟨o,issued,got⟩ := bind_ok got
  refine ⟨o,issued,?_⟩
  cases o <;> simp only [LoanOrigin.first,pure_bind] at got
  case' product => obtain ⟨_,_,got⟩ := bind_ok got
  all_goals obtain ⟨xs,done,_⟩ := bind_ok got; exact ⟨xs,done⟩

end Vive.Core.Check.Flow.Product
