import Vive.Analysis.Flow
import Vive.Core.RangeHistory
import Vive.Core.ReferenceHistory
import Vive.Core.ConservedFrame

namespace Vive.Core.Conserved
open Reference

theorem Plan.in_bounds {p : Plan proc} (fit : Fact.fit.holds start)
    (trace : Analysis.Visit (Step (p.config.graph proc)) start pc s)
    (hit : p.admits pc owner idx = true) : s.out.toNat < s.length := by
  have initial : Valid [.fit] start := by intro f h; simp only [List.mem_singleton] at h; exact h ▸ fit
  obtain ⟨fs,found,good⟩ := Analysis.FlowGraph.onVisit (meaning := Valid) p.closed initial
    join_right (fun valid permitted => Event.apply_sound valid permitted) trace
  have use := (Bool.and_eq_true_iff.mp hit).2
  simp only [found,Option.any_some] at use
  exact inside_sound good use

private theorem as_reg (h : isReg i a = true) : a = .reg i := by
  cases a with
  | lit => contradiction
  | reg n => exact congrArg IR.Arg.reg (beq_iff_eq.mp h)

private theorem below_models (p : Config) (desc : Describes p slots s)
    (left : readArg slots a = .ok x) (right : readArg slots b = .ok y) (lt : x.toNat < y.toNat) :
    Models (p.below a b) p s slots := by
  unfold Config.below
  split <;> rename_i pair
  · obtain ⟨ar,br⟩ := Bool.and_eq_true_iff.mp pair
    rw [as_reg ar] at left; rw [as_reg br] at right
    have l : s.left = x := desc.words (.cursor .left) x left
    have r : s.middle = y := desc.words .middle y right
    exact ⟨s,⟨rfl,by simpa [l,r] using lt⟩,desc⟩
  split <;> rename_i pair
  · obtain ⟨ar,br⟩ := Bool.and_eq_true_iff.mp pair
    rw [as_reg ar] at left; rw [as_reg br] at right
    have l : s.right = x := desc.words (.cursor .right) x left
    have r : s.stop = y := desc.words .stop y right
    exact ⟨s,⟨rfl,by simpa [l,r] using lt⟩,desc⟩
  · exact Models.keep desc

private theorem compared (p : Config) (desc : Describes p slots s) (fn : Cmp)
    (left : readArg slots a = .ok x) (right : readArg slots b = .ok y) :
    Models (p.compare fn a b (fn.eval x y)) p s slots := by
  cases test : fn.eval x y <;> cases fn <;> try exact Models.keep desc
  · apply below_models p desc right left
    simp [IR.Cmp.eval,UInt64.le_iff_toNat_le] at test
    omega
  · apply below_models p desc left right
    simpa [IR.Cmp.eval,UInt64.lt_iff_toNat_lt] using test

private theorem run_models (p : Config) (distinct : p.slots.Nodup) (desc : Describes p slots s)
    (executed : runOp policy slots mem op = .ok out) :
    Models (p.event out.ok op) p s out.slots := by
  cases op <;> try exact Models.forget
  case set d a =>
    obtain ⟨v,read,done⟩ := Result.bind_ok executed
    cases done
    cases a with
    | lit => exact p.write_models distinct desc d .other trivial
    | reg i => exact p.write_models distinct desc d (.copy i) read
  case bin fn d a b =>
    obtain ⟨v,left,next⟩ := Result.bind_ok executed
    obtain ⟨w,right,done⟩ := Result.bind_ok next
    cases done
    exact p.write_models distinct desc d _ (Source.bin_produced fn a b left right)
  case select fn d a b yes no =>
    obtain ⟨v,_,next⟩ := Result.bind_ok executed
    obtain ⟨w,_,next⟩ := Result.bind_ok next
    obtain ⟨k,_,done⟩ := Result.bind_ok next
    cases done
    exact p.write_models distinct desc d .other trivial
  case cmp fn a b =>
    obtain ⟨v,left,next⟩ := Result.bind_ok executed
    obtain ⟨w,right,done⟩ := Result.bind_ok next
    cases done
    exact compared p desc fn left right
  case load d src a =>
    obtain ⟨cells,_,next⟩ := Result.bind_ok executed
    obtain ⟨v,_,next⟩ := Result.bind_ok next
    cases found : cells[v.toNat]? with
    | none =>
      simp [found,pure,Except.pure] at next
      subst out
      exact Models.keep desc
    | some w =>
      simp [found,pure,Except.pure] at next
      subst out
      exact p.write_models distinct desc d .other trivial
  case store d idx val =>
    by_cases tracked : p.words.contains d = true
    · simp only [Config.event,if_pos tracked]; exact Models.forget
    have outside : d ∉ p.words := fun mem => tracked (List.contains_iff_mem.mpr mem)
    simp only [Config.event,tracked,if_false]
    obtain ⟨owner,owned,next⟩ := Result.bind_ok executed
    cases owner <;> try contradiction
    obtain ⟨i,_,next⟩ := Result.bind_ok next
    obtain ⟨w,_,done⟩ := Result.bind_ok next
    split at done <;> cases done
    · exact Models.keep desc
    · exact Models.keep (desc.store outside owned _ _)
  case call => contradiction

private theorem restored (p : Config) (desc : Describes p slots s) (args : List Nat) (returned : Slots) :
    Models (p.event ok (.call name types args windows)) p s (restoreArgs (moveArgs slots args) args returned) := by
  simp only [Config.event]
  split <;> rename_i passed
  · exact Models.forget
  · apply Models.keep (desc.keep ?_)
    intro j tracked
    apply Range.call_other
    exact fun member => passed (List.any_eq_true.mpr ⟨j,member,List.contains_iff_mem.mpr tracked⟩)

private theorem step_edge {p : Config} (atPC : proc.code[pc]? = some (.step op yes no))
    (chosen : (p.event ok op).permits s t) :
    Step (p.graph proc) pc s (if ok then yes else no) t := by
  refine ⟨_,?_,chosen⟩
  cases ok <;> simp [Config.graph,atPC,Config.edges]

/-- Missing word slots need not be initialized. Every word that can actually be
    read agrees with the simulated cursor, including after a returning call. -/
private theorem refused_step {p : Config}
    (atPC : proc.code[pc]? = some (.step (.call name types args (w :: ws)) yes no))
    (described : Describes p slots s) (visited : Analysis.Visit (Step (p.graph proc)) initial pc s) :
    ∃ t, Describes p slots t ∧ Analysis.Visit (Step (p.graph proc)) initial no t := by
  have same : Models (p.event false (.call name types args (w :: ws))) p s slots := by
    simp only [Config.event]
    split
    · exact Models.forget
    · exact Models.keep described
  obtain ⟨_,chosen,observed⟩ := same
  exact ⟨_,observed,.next visited (step_edge atPC chosen)⟩

private theorem project_visit (p : Config) (distinct : p.slots.Nodup)
    (trace : Analysis.Visit (Reference.RawStep proc policy) start pc slots) :
    ∃ x, Describes p slots x ∧ Analysis.Visit (Step (p.graph proc)) (project p start) pc x := by
  induction trace with
  | entry => exact ⟨_,project_describes ..,.entry⟩
  | next _ edge prior =>
    obtain ⟨s,described,visited⟩ := prior
    cases edge with
    | jump atPC =>
      exact ⟨s,described,.next visited ⟨.keep,by simp [Config.graph,atPC,Config.edges],rfl⟩⟩
    | op atPC executed =>
      obtain ⟨t,chosen,observed⟩ := run_models p distinct described executed
      exact ⟨t,observed,.next visited (step_edge atPC chosen)⟩
    | scheduled atPC observed =>
      have model := fun op ok before after (run : Provider.Observed proc.decl op before ok after) =>
        (show Models (p.event ok op) p s after from by cases run <;> exact Models.forget)
      obtain ⟨t,chosen,abstract_⟩ := model _ _ _ _ observed
      exact ⟨t,abstract_,.next visited (step_edge atPC chosen)⟩
    | denied atPC why =>
      refine ⟨_,described,.next visited (step_edge (ok := false) atPC ?_)⟩
      cases why <;> trivial
    | windowRefused atPC => exact refused_step atPC described visited
    | call atPC ok returned =>
      obtain ⟨t,chosen,observed⟩ := restored (ok := ok) p described _ returned
      exact ⟨t,observed,.next visited (step_edge atPC chosen)⟩

/-- These are exactly the unsigned comparisons emitted in the full dispatch. -/
def Config.guardsHold (p : Config) (inputs : List (Nat × Nat)) (s : Slots) :=
  Range.word s p.first ≤ Range.word s p.middle ∧ Range.word s p.middle ≤ Range.word s p.stop ∧
  ∀ g ∈ p.fullGuards inputs, Range.word s g.2 ≤ Range.extent s g.1

private theorem Config.entry_fit {p : Config} (gate : p.guardsHold gs start) : Fact.fit.holds (project p start) := by
  have last : (p.storage,p.stop) ∈ p.fullGuards gs := List.mem_append_right _ (List.mem_cons_self ..)
  exact ⟨gate.1,gate.2.1,gate.2.2 (p.storage,p.stop) last⟩

private theorem Config.stillGuarded (p : Config) {owner limit : Nat} (present : (owner,limit) ∈ gs)
    (needed : limit = p.middle → (owner,p.stop) ∉ gs) : (owner,limit) ∈ p.fullGuards gs := by
  apply List.mem_append_left
  apply List.mem_filter.mpr ⟨present,?_⟩
  by_cases middle : limit = p.middle
  · have missing := needed middle
    simp [middle,List.contains_iff_mem,missing]
  · simp [middle]

/-- The full dispatch also justifies every input-only range certificate,
    including a middle guard removed because stop bounds that storage. -/
theorem Plan.input_guards {plan : Plan proc} {ranges : Range.Plan proc}
    (gate : plan.config.guardsHold ranges.guards s) : ranges.guardsHold s := by
  let p := plan.config
  change p.guardsHold ranges.guards s at gate
  have separate : p.middle ≠ p.stop := by
    intro equal
    have impossible := p.slot_inj plan.distinct (a := .middle) (b := .stop) equal
    contradiction
  intro g present
  obtain ⟨owner,limit⟩ := g
  by_cases redundant : limit = p.middle ∧ (owner,p.stop) ∈ ranges.guards
  · have stop := gate.2.2 (owner,p.stop) (p.stillGuarded redundant.2 (fun equal => False.elim (separate equal.symm)))
    rw [redundant.1]
    exact Nat.le_trans gate.2.1 stop
  · apply gate.2.2
    exact p.stillGuarded present (fun equal member => redundant ⟨equal,member⟩)

theorem Plan.reference_bound {plan : Plan proc} (gate : plan.config.guardsHold inputs start)
    (trace : Analysis.Visit (Reference.RawStep proc policy) start pc slots) (hit : plan.admits pc owner idx = true)
    (index : readArg slots idx = .ok v) : v.toNat < Range.extent slots owner := by
  obtain ⟨s,rep,visited⟩ := project_visit plan.config plan.distinct trace
  have bound := plan.in_bounds (Config.entry_fit gate) visited hit
  have tags := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1
  obtain ⟨rfl,rfl⟩ := And.intro (beq_iff_eq.mp tags.1) (as_reg tags.2)
  have out : s.out = v := rep.words (.cursor .out) v index
  rw [out,rep.length] at bound
  exact bound

theorem Plan.reference_store {plan : Plan proc} {ownerId : Nat} (gate : plan.config.guardsHold inputs start)
    (trace : Analysis.Visit (Reference.RawStep proc policy) start pc slots) (hit : plan.admits pc owner idx = true)
    (view : liveAt slots owner = .ok (.owner ownerId cells)) (index : readArg slots idx = .ok v)
    (value : readArg slots arg = .ok w) :
    runOp policy slots m (.store owner idx arg) = .ok ⟨true,slots.set! owner (some (.owner ownerId (cells.set! v.toNat w))),m⟩ := by
  have bound := plan.reference_bound gate trace hit index
  simp [Range.extent,OwnerHeaders.header,OwnerHeaders.tag,view,bind,Except.bind,pure,Except.pure,Except.toOption,Array.toSubarray,Subarray.size] at bound
  simp [runOp,view,index,value,bound,bind,Except.bind,pure,Except.pure]

end Vive.Core.Conserved
