-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Creation

/-! Declared positions and immediate lenders of primitive writes.
    Their coverage is checked in the incoming source frame. -/
namespace Vive.Core.Check.Flow.Creation

open Result
open Typing (Env Roots From Obligations writeRoots loanSource)
open AccessFacts (Sources)

def position : Roots → Bool
  | .exact _ none | .product .. => true
  | _ => false

def Backed (g : Env) : Op → Prop
  | .move _ dst => ∀ r ∈ (g.roots dst).toList, position r
  | .destination (.claim dst src _) | .openSpan dst src .. => ∀ r ∈ (g.roots dst).toList, src ∈ r.roots
  | _ => True

instance : Decidable (Backed g op) := by unfold Backed; split <;> infer_instance

private theorem present {f : Live} {src : Nat} (eq : f[src]! = .loan roots) : f[src]? = some (.loan roots) := by
  cases at_ : f[src]? <;> rw [getElem!_def,at_] at eq <;> first | contradiction | exact congrArg some eq

theorem moves (p : Parents c g) (backed : Backed g (.move a b)) :
    Ensures (fun _ => Obligations g s (.move a b)) (transfer c pc blocked s (.move a b)) := by
  simp only [transfer,ensures_bind,ensures_pure,bind_assoc]
  intros
  rename_i run_
  cases eq : (c.slot b).origins
  · simp [Ensures,Obligations,p.none_ _ eq]
  rw [eq] at run_
  obtain ⟨roots,hit,run_⟩ := bind_ok run_
  have actual := p.named b _ _ eq hit
  have known := backed roots (by simp [actual])
  have duty : Obligations g s (.move a b) ↔ s[a]? = some (.loan roots) := by simp [Obligations,actual]
  cases roots
  case' exact _ field => cases field
  all_goals try contradiction
  all_goals
    obtain ⟨_,ok,_⟩ := bind_ok run_
    apply duty.mpr
    apply present
    first | exact ScopedRecords.checkSource_ok.mp ok | exact ScopedRecords.checkPair_ok.mp ok

theorem duties (p : Parents c g) (backed : Backed g op) (simple : AccessFacts.simple op) :
    Ensures (fun _ => Obligations g s op) (transfer c pc (SlotState.hasLoan s) s op) := by
  apply AccessFacts.duties_of_move simple
  rintro a b rfl
  exact moves p backed

private theorem written (mem : (.write,i) ∈ (Typing.operands op).1) :
    (i,SlotState.live) ∈ Typing.changes op (fun _ => .live) .vacant := by
  rw [Typing.changes_roles,List.mem_filterMap]
  exact ⟨(.write,i),mem,rfl⟩

private theorem one {i j : Nat} (mem : (i,SlotState.live) ∈ [(j,SlotState.live)]) : i = j :=
  (Prod.mk.inj (List.mem_singleton.mp mem)).1

private theorem supported (backed : ∀ r ∈ (g.roots dst).toList, src ∈ r.roots) : From g s dst (.exact src none) := by
  intro r at_ j orig
  cases List.mem_singleton.mp orig
  exact CoveredBy.named (g.windowHomes.named (backed _ at_))

set_option maxHeartbeats 0 in
theorem sources (p : Parents c g) (simple : direct op) (backed : Backed g op)
    (ok : transfer c pc blocked s op = .ok out) : Sources g s op := by
  rintro ⟨role,i⟩ mem write root src
  cases role <;> try contradiction
  have dest := written mem
  have origin := Option.mem_toList.mp src
  clear mem write src
  cases op
  case' bank a | host a | protocol a | destination a | object a => cases a
  case' openWindow w => cases w
  case' borrow _ _ path => obtain ⟨edit,_⟩ := path; cases edit
  all_goals try contradiction
  all_goals simp only [writeRoots,loanSource] at origin
  all_goals try contradiction
  case' openWindow => rw [Typing.changes_window] at dest
  case' host.table => rw [Typing.changes_table] at dest
  all_goals have eq := one dest
  all_goals subst i
  case' host.table | host.shareBytes => simp only [transfer,HostView.Operation.destination,bind_assoc] at ok
  case' host.get =>
    split at origin <;> try contradiction
    rename_i byte
    rw [←p.ty] at byte
    simp only [transfer,HostView.Operation.destination,byte,if_true] at ok
  all_goals cases Option.some.inj origin
  all_goals try exact supported backed
  all_goals try simp only [transfer,bind_assoc] at ok
  all_goals repeat' first
    | exact p.sources read
    | obtain ⟨_,read,ok⟩ := bind_ok ok
    | split at ok
    | split at read <;> replace ok := read
    | contradiction
  rename_i plain _ _ _ _ _ _
  have empty := p.none_ _ (Option.isNone_iff_eq_none.mp plain)
  simp [From,empty]

end Vive.Core.Check.Flow.Creation
