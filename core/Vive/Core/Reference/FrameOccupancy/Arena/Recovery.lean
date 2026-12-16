-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Payload
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Execution

namespace Vive.Core.Reference.Ownership.Arena
open Machine
open Scheduler (Activation Task World)
open Interleaving (suspend)

variable {c : Arena.Certificate src p entry} {x : Payload}

def Payload.recovery (x : Payload) (f g : Frame) (m n : Memory) :=
  ∃ dst pool y z, f.proc.code[f.pc]? = some (.step (.destination (.finish dst pool)) y z) ∧
    g.pc = y ∧ x.collected f.slots m dst pool ⟨true,g.slots,n⟩

theorem carried (frame_ : FrameOK c args f) (held : x.stored m)
    (world : Valid p.records tags m) (needs : Requires tags f m)
    (run : Machine.advance p policy f ks m = .ok next) :
    x.stored (memory next) ∨ ∃ g n, next = .next g ks n ∧ x.recovery f g m n := by
  cases InstructionStep.observed run with
  | fault site =>
    obtain ⟨entries,valid⟩ := Destruction.stack_accounts (f.unwinding :: ks.map Continuation.unwinding)
    obtain ⟨_,done⟩ := Destruction.fault_inventory p policy f ks m site valid
    cases Except.ok.inj (run.symm.trans done)
    exact .inl (Payload.keep held ⟨rfl,rfl⟩)
  | jump | refused | call => exact .inl held
  | ret => cases ks <;> exact .inl held
  | @op op y z out site raw =>
    obtain ⟨_,body,point⟩ := frame_
    have law := point.atSite body site
    unfold Rule at law
    split at law
    · rename_i eq; cases eq
      rcases Payload.transfer held world (needs _ _ _ site) point.matched law.1 raw with stored|⟨dst,pool,rfl,published⟩
      · exact .inl stored
      have good := published.2.2.1
      refine .inr ⟨_,_,rfl,dst,pool,_,_,site,by simp [good],?_⟩
      exact ⟨published.1,published.2.1,rfl,published.2.2.2⟩
    · rename_i plain
      exact .inl (Payload.keep held (ordinary (fun _ same => plain _ y z (by rw [same])) raw))

/-- A concrete pair of worker activations in the same position. The
    suspended parent and every sibling are unchanged. -/
inductive Selected (a b : Activation) : Task → Task → Prop where
  | here : Selected a b (.active a) (.active b)
  | left (child : Selected a b l u) : Selected a b (.joining k f cut l r) (.joining k f cut u r)
  | right (child : Selected a b r u) : Selected a b (.joining k f cut l r) (.joining k f cut l u)

theorem Selected.required (h : Selected a b t u) (known : Needs tags m t) : Requires tags a.frame m := by
  induction h with
  | here => exact known
  | left _ ih => exact ih known.1
  | right _ ih => exact ih known.2

def Payload.collectedAt (x : Payload) (p : Checked) (policy : RunPolicy) (t : Task) (m : Memory) (u : Task) (n : Memory) :=
  ∃ a b, Selected a b t u ∧ Machine.advance p policy a.frame a.stack m = .ok (.next b.frame b.stack n) ∧
    x.recovery a.frame b.frame m n

private theorem act (h : Interleaving.Hosted.Action p policy m t u n) (forest : Forest c policy q args t)
    (known : Needs tags m t) (valid : Valid p.records tags m) (held : x.stored m) :
    x.stored n ∨ x.collectedAt p policy t m u n := by
  cases h with
  | same | denied | launch | joined => exact .inl held
  | scheduled _ _ update _ =>
    cases update with
    | same => exact .inl held
    | cleanup effects => exact .inl (Payload.keep held (unchanged_cleanup effects))
  | stop raw | advance raw =>
    cases forest with | active now =>
      obtain ⟨_,current_,_⟩ := now.now
      rcases carried current_ held valid known raw with same|⟨g,mem,eq,finish⟩
      · exact .inl same
      first
      | contradiction
      | obtain ⟨rfl,_,rfl⟩ := Machine.Next.next.inj eq
        exact .inr ⟨_,_,.here,raw,finish⟩

theorem Payload.event (step : Interleaving.Hosted.Event driver p cfg policy t w host next v after)
    (forest : Forest c policy q args t) (known : Needs tags w.memory t) (valid : Valid p.records tags w.memory)
    (held : x.stored w.memory) :
    x.stored v.memory ∨ x.collectedAt p policy t w.memory next v.memory := by
  induction step generalizing q args with
  | ordinary _ action => exact act action forest known valid held
  | wait => exact .inl held
  | call receipt =>
    exact .inl (Payload.keep held (by dsimp only; rw [receipt.confined.frame]; exact ⟨rfl,rfl⟩))
  | left _ ih =>
    cases forest with | joining _ _ _ _ l _ =>
      rcases ih l known.1 valid held with unchanged|⟨_,_,selected,step,taken⟩
      · exact .inl unchanged
      · exact .inr ⟨_,_,.left selected,step,taken⟩
  | right _ ih =>
    cases forest with | joining _ _ _ _ _ r =>
      rcases ih r known.2 valid held with unchanged|⟨_,_,selected,step,taken⟩
      · exact .inl unchanged
      · exact .inr ⟨_,_,.right selected,step,taken⟩

def Payload.filledAt (x : Payload) (p : Checked) (policy : RunPolicy) (t : Task) (m : Memory) (u : Task) (n : Memory) :=
  ∃ a b view ticket item y z, Selected a b t u ∧
    a.frame.proc.code[a.frame.pc]? = some (.step (.destination (.fill view ticket item)) y z) ∧
    x.deposit a.frame.slots view ticket item ∧ Machine.advance p policy a.frame a.stack m = .ok (.next b.frame b.stack n)

theorem Payload.filledAt.stored (ran : x.filledAt p policy t m u n) (valid : Needs tags m t) : x.stored n := by
  obtain ⟨a,b,_,_,_,_,_,at_,site,deposit,step⟩ := ran
  obtain ⟨out,raw,same⟩ := Destination.machine_step site step
  rw [(Machine.Next.next.inj same).2.2]
  exact Payload.published deposit (at_.required valid _ _ _ site) raw

namespace Linear
open FrameOccupancy.Composition (Inputs)

theorem Certificate.published (law : Linear.Certificate c) (typed : Inputs p.records c.root.decl args)
    (empty_ : Linear.Closed w.memory) (answers : Interleaving.Hosted.Respondent p c.names driver)
    (accounted : Interleaving.Hosted.Accounted driver p bond) (funds : Asset.capacity.frame args + bond host .capacity ≤ w.memory.held)
    (past : Interleaving.Hosted.run driver p cfg policy (Interleaving.Execution.start c.root args banks) (w,host) ticks admit =
      .ok (t,v,after)) (ran : x.filledAt p policy t v.memory u n) : x.stored n := by
  obtain ⟨forest,_,⟨_,claims⟩,_⟩ := law.parallel typed empty_ answers accounted funds past
  exact ran.stored (law.needs (other := Linear.nothing) forest claims (fun _ => rfl))

end Linear

end Vive.Core.Reference.Ownership.Arena
