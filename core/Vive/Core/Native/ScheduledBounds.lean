-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.BoundsProof
import Vive.Core.Reference.Interleaving.Closed

/-! Carry the caller's bounds into each live worker. The proof visits
    the actual task tree without serializing memory or completing a sibling. -/
namespace Vive.Core.Native.Bounds
open Reference Interleaving Optimizer

/-- Only opaque results whose promises cannot be recovered from the
    by-value ABI require a stronger supplier. -/
def ExtraFacts (l : Lowering) :=
  ∀ q ∈ l.graph.procs, q.decl.nativeLeaf.isSome →
    (contract q.decl (InputPlan.analyze l.graph) l.effects.returned).byValue = false →
    ∀ args ok out, args.size = q.decl.args.length → Hosted.Supply l.graph q.decl args ok out →
      supply l q.decl args ok out

theorem noExtraFacts (all_ : (inspect l).providers.all (·.byValue) = true) : ExtraFacts l := by
  intro q member leaf unknown
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp leaf
  have contains : contract q.decl (InputPlan.analyze l.graph) l.effects.returned ∈ (inspect l).providers :=
    List.mem_filterMap.mpr ⟨q,member,by simp [hit]⟩
  have ok := List.all_eq_true.mp all_ _ contains
  rw [unknown] at ok
  contradiction

private theorem supplied (links : linked l) (extra : ExtraFacts l)
    (path : Hosted.Path l.graph policy q start pc s) (member : q ∈ l.graph.procs) :
    Provider.History l.graph policy (supply l) q start pc s := by
  induction path with
  | entry => exact .entry
  | jump _ site ih => exact .jump (ih member) site
  | op _ site ran ih => exact .op (ih member) site ran
  | scheduled _ site ran ih => exact .scheduled (ih member) site ran
  | denied _ site no ih => exact .denied (ih member) site no
  | windowRefused _ site no ih => exact .windowRefused (ih member) site no
  | call _ site entered found _ ret ih body =>
    exact .call (ih member) site entered found (body (List.mem_of_find?_eq_some found)) ret
  | @native q _ i _ name _ xs _ _ _ actual _ f provider ok out _ site prepared found leaf reply ih =>
    refine .native (ih member) site prepared found leaf ?_
    have callee := List.mem_of_find?_eq_some found
    have nameEq := beq_iff_eq.mp (List.find?_some (p := fun z : CheckedProc => z.decl.name == name) found)
    obtain ⟨bound,code⟩ := Array.getElem?_eq_some_iff.mp site
    have checked := Array.all_eq_true.mp (linked_at links member).2.2 i bound
    have arity : actual.size = f.decl.args.length := by
      simp only [code,callFits,←nameEq,(linked_at links callee).1,Option.any_some,beq_iff_eq] at checked
      exact (prepare_size prepared).trans checked.symm
    cases byVal : (contract f.decl (InputPlan.analyze l.graph) l.effects.returned).byValue with
    | true =>
      obtain ⟨_,_,rfl⟩ := reply
      exact staged_supply l arity byVal
    | false => exact extra f callee (by simp [leaf]) byVal _ _ _ arity reply

private theorem current (links : linked l) (extra : ExtraFacts l) (initial : root ∈ l.graph.procs)
    (arrival : Provider.Arrival l.graph policy (supply l) root first q (entrySlots q args))
    (here : Hosted.Current l.graph policy q args f ks) :
    ∃ start, Provider.Arrival l.graph policy (supply l) root first f.proc start ∧
      Provider.History l.graph policy (supply l) f.proc start f.pc f.slots := by
  have project {proc start ks}
      (stack : Provider.SavedPath l.graph policy (Hosted.Supply l.graph) q (entrySlots q args) proc start ks) :
      Provider.Arrival l.graph policy (supply l) root first proc start := by
    induction stack with
    | root => exact arrival
    | push _ path site prep found _ ih =>
      exact .called ih (supplied links extra path (ih.member initial)) .current site prep found
  obtain ⟨_,stack,history⟩ := here
  have start := project stack
  exact ⟨_,start,supplied links extra history (start.member initial)⟩

private theorem worker (links : linked l) (extra : ExtraFacts l) (initial : root ∈ l.graph.procs)
    (state : Hosted.Forest source l.graph names policy q args t)
    (arrival : Provider.Arrival l.graph policy (supply l) root first q (entrySlots q args))
    (found : Hosted.focus route t = some a) :
    ∃ start, Provider.Arrival l.graph policy (supply l) root first a.frame.proc start ∧
      Provider.History l.graph policy (supply l) a.frame.proc start a.frame.pc a.frame.slots := by
  induction state generalizing route with
  | active _ here =>
    cases route <;> simp [Hosted.focus] at found
    cases found
    exact current links extra initial arrival here
  | done => cases route <;> simp [Hosted.focus] at found
  | joining _ here site _ left right _ _ il ir =>
    obtain ⟨_,outer,past⟩ := current links extra initial arrival here
    obtain ⟨_,gate,⟨_,lc⟩,⟨_,rc,_⟩⟩ := ParallelReturn.site_calls _ _ _ site
    have launched := Provider.History.scheduled past gate .gate
    cases route with
    | nil => contradiction
    | cons side rest =>
      cases side with
      | false => exact il (.called outer launched .current lc (prepare_empty _ _) (Provider.resolved left)) found
      | true => exact ir (.called outer launched (.sibling lc) rc (prepare_empty _ _) (Provider.resolved right)) found

/-- In any live arm, every matching removal at the reached instruction
    fits its actual storage. The selected entry frame also identifies
    the gate that a specialized worker must satisfy. -/
theorem scheduled
    (built : Lowering.prepare graph entry names observe fresh loans layout knownInputs policy opts separate imports abi = .ok l)
    (passed : (inspect l).providerTables = true) (extra : ExtraFacts l)
    {c : Hosted.Certificate input l.graph entry} (typed : FrameOccupancy.Composition.Inputs l.graph.records c.proc.decl args)
    (answers : Hosted.Respondent l.graph c.frame.names driver)
    (ran : Hosted.run driver l.graph cfg exec (Execution.start c.proc args banks)
      (world,host) ticks admit = .ok (task,m,next))
    (active : Hosted.focus route task = some a)
    (w : WorkerPlan) (selected : w ∈ (l.planWorkers reader_ kernels).workers)
    (body : w.proc = a.frame.proc) :
    ∃ start, Provider.Arrival l.graph exec (supply l) c.proc (entrySlots c.proc args) w.proc start ∧
      Provider.History l.graph exec (supply l) w.proc start a.frame.pc a.frame.slots ∧
      ∀ variant op access value n,
        Elision.dispatched w.toWorker start variant →
        (GuardedAccess.resolve w.toProcedure a.frame.pc op variant none).1 = .proved →
        Access.ofOp op = some access → readArg a.frame.slots access.index = .ok value →
        Elision.Storage a.frame.slots access.owner access.kind n → value.toNat + access.width ≤ n := by
  have links := (Bool.and_eq_true_iff.mp passed).1
  have found := c.resolved
  rw [Checked.findProc?_eq] at found
  have live := (Hosted.prefixes typed answers ran).1
  obtain ⟨start,arrival,path⟩ := worker links extra (List.mem_of_find?_eq_some found) live .root active
  rw [←body] at arrival path
  refine ⟨start,arrival,path,?_⟩
  intro variant op access value n gate observed address index storage
  exact provider_frame built passed selected observed address found typed.arity arrival path gate index storage

end Vive.Core.Native.Bounds

