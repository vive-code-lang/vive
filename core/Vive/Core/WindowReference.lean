import Vive.Analysis.Flow
import Vive.Core.WindowTransfer
import Vive.Core.ReferenceFacts
import Vive.Core.ReferenceHistory

namespace Vive.Core.Window
open Reference

theorem Plan.in_bounds {plan : Plan proc} (visit : Analysis.Visit (Step (plan.config.graph proc)) start pc x)
    (admitted : plan.admits pc owner idx = true) : (x.arg idx).toNat < x.length := by
  obtain ⟨f,found,b,n,fit⟩ := Analysis.FlowGraph.onVisit plan.closed (empty_sound (x := start))
    join_right (fun valid permitted => by
      split
      · exact plan.config.rebase_sound (Action.apply_sound valid permitted)
      · exact Action.apply_sound valid permitted) visit
  have evidence := (Bool.and_eq_true_iff.mp admitted).2
  simp only [found,Option.any_some] at evidence
  obtain ⟨positive,tag⟩ := Bool.and_eq_true_iff.mp evidence
  have index := role_sound fit idx
  rw [beq_iff_eq.mp tag] at index
  change (x.arg idx).toNat ≤ b + n / 2 at index
  have nonempty := fit.2.1 positive
  have total := fit.1
  omega

/-- Observe a word frame and one span through the same reads as reference execution.
    Values without the corresponding representation carry no initial facts. -/
def project (owner : Nat) (s : Slots) : State :=
  ⟨fun i => (readArg s (.reg i)).toOption.getD 0, (readLength s owner).toOption.getD 0⟩

private theorem seen (h : readArg s a = .ok w) : (project i s).arg a = w := by
  cases a with
  | reg j => change (readArg s (.reg j)).toOption.getD 0 = w; rw [h]; rfl
  | lit v => exact Except.ok.inj h

private theorem extent (h : readWords s i = .ok xs) : (project i s).length = xs.size := by
  change (readLength s i).toOption.getD 0 = xs.size
  rw [readLength_of_readWords h]
  rfl

private theorem write_permits (p : Config) (shape : p.slots = s.size) (d : Nat)
    (meaning : e.means (project p.span s) w) :
    (p.write d e).permits (project p.span s) (project p.span (s.set! d (some (.word w)))) := by
  unfold Config.write
  split
  · rename_i eligible
    obtain ⟨other,inside⟩ := Bool.and_eq_true_iff.mp eligible
    have different : d ≠ p.span := by simpa using other
    have inBounds : d < s.size := by simpa [shape] using inside
    refine ⟨?_,?_,?_⟩
    · simp [project, readLength, liveAt, Array.set!_eq_setIfInBounds, different]
    · intro j ne
      simp [project, readArg, liveAt, Array.set!_eq_setIfInBounds, Ne.symm ne]
    · simpa [project, readArg, liveAt, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_self_of_lt inBounds] using meaning
  · trivial


private theorem run_permits (p : Config) (shape : p.slots = s.size)
    (raw : runOp policy s m op = .ok out) :
    (p.action op out.ok).permits (project p.span s) (project p.span out.slots) := by
  cases op <;> try exact True.intro
  case set dst a =>
    obtain ⟨w,read,done⟩ := Result.bind_ok raw
    cases done
    exact write_permits p shape dst (seen read).symm
  case bin fn dst a b =>
    obtain ⟨l,left,next⟩ := Result.bind_ok raw
    obtain ⟨r,right,done⟩ := Result.bind_ok next
    cases done
    apply write_permits p shape
    simpa only [← seen (i := p.span) left, ← seen (i := p.span) right] using
      (Expr.bin_sound (x := project p.span s) fn a b)
  case cmp fn a b =>
    obtain ⟨l,left,next⟩ := Result.bind_ok raw
    obtain ⟨r,right,done⟩ := Result.bind_ok next
    cases done
    simpa only [Config.action, ← seen (i := p.span) left, ← seen (i := p.span) right] using
      (compare_sound (x := project p.span s) fn a b)
  case select fn dst a b yes no =>
    obtain ⟨l,_,next⟩ := Result.bind_ok raw
    obtain ⟨r,_,next⟩ := Result.bind_ok next
    obtain ⟨w,read,done⟩ := Result.bind_ok next
    cases done
    apply write_permits p shape
    split at read
    · exact Or.inl (seen read).symm
    · exact Or.inr (seen read).symm
  case len dst source =>
    obtain ⟨n,read,done⟩ := Result.bind_ok raw
    cases done
    apply write_permits p shape
    change (if source == p.span then Expr.length else .unknown).means _ _
    by_cases eq : source = p.span
    · subst source
      simp only [beq_self_eq_true, if_true, Expr.means, project, read, Except.toOption]
      exact Nat.mod_le .. 
    · simp [eq, Expr.means]
  case load dst source idx =>
    obtain ⟨cells,_,next⟩ := Result.bind_ok raw
    obtain ⟨w,_,next⟩ := Result.bind_ok next
    cases atIndex : cells[w.toNat]? with
    | none =>
      simp [atIndex, pure, Except.pure] at next
      subst out
      rfl
    | some v =>
      simp [atIndex, pure, Except.pure] at next
      subst out
      exact write_permits p shape dst (e := .unknown) trivial


private theorem project_visit {plan : Plan proc} {initial : Slots} (entry : initial.size = proc.decl.slots.length)
    (trace : Analysis.Visit (RawStep proc policy) initial pc frame) :
    plan.config.slots = frame.size ∧
      Analysis.Visit (Step (plan.config.graph proc)) (project plan.config.span initial)
        pc (project plan.config.span frame) := by
  have admittedAt {pc : Nat} {ins : Instr} (atPC : proc.code[pc]? = some ins) : supported ins = true :=
    (Array.all_eq_true'.mp plan.supportedProc) _ (Array.mem_of_getElem? atPC)
  induction trace with
  | entry => exact ⟨plan.frameSize.trans entry.symm,.entry⟩
  | next _ edge before =>
    obtain ⟨shape,visited⟩ := before
    cases edge with
    | jump atPC =>
      refine ⟨shape,.next visited ⟨.keep,?_,rfl⟩⟩
      simp [Config.graph,atPC,Config.edges]
    | op atPC executed =>
      refine ⟨shape.trans (run_size executed).symm,.next visited ⟨_,?_,run_permits plan.config shape executed⟩⟩
      simp only [Config.graph, Array.getElem?_map, atPC, Option.map_some, Option.getD_some, Config.edges]
      split <;> simp_all [Config.edges]
    | scheduled atPC why | denied atPC why => cases why <;> exact Bool.noConfusion (admittedAt atPC)
    | windowRefused atPC => exact Bool.noConfusion (admittedAt atPC)
    | call atPC _ _ => exact Bool.noConfusion (admittedAt atPC)

/-- Every word load admitted by native emission has an in-bounds index in the
    original interpreter, including frames reached through arbitrarily many
    loop iterations. Its checked failure edge is therefore unreachable. -/
theorem Plan.reference_read_in_bounds {plan : Plan proc}
    {initial : Slots} (entry : initial.size = proc.decl.slots.length)
    (trace : Analysis.Visit (RawStep proc policy) initial pc frame)
    (admitted : plan.admits pc owner idx = true)
    (view : readWords frame owner = .ok cells) (index : readArg frame idx = .ok i) :
    i.toNat < cells.size := by
  have same : owner = plan.config.span :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp admitted).1).1
  subst owner
  have bounded := plan.in_bounds (project_visit entry trace).2 admitted
  simpa only [seen index, extent view] using bounded


/-- The guard-free read performs the same assignment and takes the same
    continuation as the original checked load. -/
theorem Plan.reference_load {plan : Plan proc} {initial : Slots} (entry : initial.size = proc.decl.slots.length)
    (trace : Analysis.Visit (RawStep proc policy) initial pc frame)
    (admitted : plan.admits pc owner idx = true)
    (view : readWords frame owner = .ok cells) (index : readArg frame idx = .ok i) (dst : Nat) :
    ∃ w, cells[i.toNat]? = some w ∧ runOp policy frame mem (.load dst owner idx) =
      .ok ⟨true,frame.set! dst (some (.word w)),mem⟩ := by
  have inside := plan.reference_read_in_bounds entry trace admitted view index
  have found := getElem?_pos cells i.toNat inside
  exact ⟨_,found,by simp [runOp,view,index,found,bind,Except.bind,pure,Except.pure]⟩

end Vive.Core.Window
