import Vive.Values.WindowBounds
import Vive.Values.Run

namespace Vive.Values.Window
open Reference

/-- Observe a word frame and one span through the same reads as reference execution.
    Values without the corresponding representation carry no initial facts. -/
def project (owner : Nat) (s : Slots) (m : Memory) : State :=
  ⟨fun i => (readArg s (.reg i)).toOption.getD 0, (readLength s m owner).toOption.getD 0⟩

private theorem seen (h : readArg s a = .ok w) : (project i s m).arg a = w := by
  cases a with
  | reg j => change (readArg s (.reg j)).toOption.getD 0 = w; rw [h]; rfl
  | lit v => exact Except.ok.inj h

private theorem extent (h : readWords s i = .ok xs) : (project i s m).length = xs.size := by
  change (readLength s m i).toOption.getD 0 = xs.size
  cases found : liveAt s i with
  | error => simp [readWords, found, bind, Except.bind] at h
  | ok v =>
    cases v <;> simp [readWords, readLength, found, bind, Except.bind, pure, Except.pure] at h ⊢
    all_goals try (subst xs; simp [Except.toOption, Array.toSubarray, Subarray.size])
    case reference v =>
      cases v <;> simp [readWords, readLength, found, bind, Except.bind, pure, Except.pure] at h ⊢
      subst xs; simp [Except.toOption, Array.toSubarray, Subarray.size]

private theorem write_permits (p : Config) (shape : p.slots = s.size) (d : Nat)
    (meaning : e.means (project p.span s m) w) :
    (p.write d e).permits (project p.span s m) (project p.span (s.set! d (some (.word w))) m) := by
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


private theorem wrote (p : Config) (shape : p.slots = s.size) (d : Nat)
    (meaning : e.means (project p.span s m) w) :
    (p.write d e).permits (project p.span s m) (project p.span (s.set! d (some (.word w))) m) ∧
    (s.set! d (some (.word w))).size = s.size :=
  ⟨write_permits p shape d meaning, by simp [Array.set!_eq_setIfInBounds]⟩

private theorem bound {v : Result α} {f : α → Result β} (h : (v >>= f) = .ok y) :
    ∃ a, v = .ok a ∧ f a = .ok y := by
  cases v with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

private theorem run_permits (p : Config) (shape : p.slots = s.size)
    (supportedOp : supported (.step op yes no) = true) (raw : runOp policy s m op = .ok out) :
    (p.action op out.ok).permits (project p.span s m) (project p.span out.slots out.mem) ∧
    out.slots.size = s.size := by
  cases op <;> try contradiction
  case set dst a =>
    obtain ⟨w,read,done⟩ := bound raw
    cases done
    exact wrote p shape dst (seen read).symm
  case bin fn dst a b =>
    obtain ⟨l,left,next⟩ := bound raw
    obtain ⟨r,right,done⟩ := bound next
    cases done
    apply wrote p shape
    simpa only [← seen (i := p.span) (m := m) left, ← seen (i := p.span) (m := m) right] using
      (Expr.bin_sound (x := project p.span s m) fn a b)
  case cmp fn a b =>
    obtain ⟨l,left,next⟩ := bound raw
    obtain ⟨r,right,done⟩ := bound next
    cases done
    refine ⟨?_,rfl⟩
    simpa only [Config.action, ← seen (i := p.span) (m := m) left, ← seen (i := p.span) (m := m) right] using
      (compare_sound (x := project p.span s m) fn a b)
  case select fn dst a b yes no =>
    obtain ⟨l,_,next⟩ := bound raw
    obtain ⟨r,_,next⟩ := bound next
    obtain ⟨w,read,done⟩ := bound next
    cases done
    apply wrote p shape
    split at read
    · exact Or.inl (seen read).symm
    · exact Or.inr (seen read).symm
  case move src dst =>
    obtain ⟨v,_,done⟩ := bound raw
    cases done
    exact ⟨trivial,by simp [Array.set!_eq_setIfInBounds]⟩
  case drop src =>
    obtain ⟨v,_,done⟩ := bound raw
    cases done
    exact ⟨trivial,by simp [Array.set!_eq_setIfInBounds]⟩
  case openSpan dst source start count =>
    obtain ⟨cells,_,next⟩ := bound raw
    obtain ⟨a,_,next⟩ := bound next
    obtain ⟨n,_,next⟩ := bound next
    cases opened : Span.project cells a.toNat n.toNat with
    | none =>
      simp [opened,pure,Except.pure] at next
      subst out
      exact ⟨trivial,rfl⟩
    | some view =>
      simp [opened,pure,Except.pure] at next
      subst out
      exact ⟨trivial,by simp [Array.set!_eq_setIfInBounds]⟩
  case len dst source =>
    obtain ⟨n,read,done⟩ := bound raw
    cases done
    apply wrote p shape
    change (if source == p.span then Expr.length else .unknown).means _ _
    by_cases eq : source = p.span
    · subst source
      simp only [beq_self_eq_true, if_true, Expr.means, project, read, Except.toOption]
      exact Nat.mod_le .. 
    · simp [eq, Expr.means]
  case load dst source idx =>
    obtain ⟨cells,_,next⟩ := bound raw
    obtain ⟨w,_,next⟩ := bound next
    cases atIndex : cells[w.toNat]? with
    | none =>
      simp [atIndex, pure, Except.pure] at next
      subst out
      exact ⟨rfl,rfl⟩
    | some v =>
      simp [atIndex, pure, Except.pure] at next
      subst out
      exact wrote p shape dst (e := .unknown) trivial


/-- One intraprocedural transition of the reference interpreter. A selected
    procedure contains no calls. Return and fault terminate its frame. -/
inductive RawStep (proc : CheckedProc) (policy : RunPolicy) :
    Nat → (Slots × Memory) → Nat → (Slots × Memory) → Prop where
  | jump (atPC : proc.code[pc]? = some (.jump dst)) : RawStep proc policy pc frame dst frame
  | op (atPC : proc.code[pc]? = some (.step instr yes no))
      (executed : runOp policy s m instr = .ok out) :
      RawStep proc policy pc (s,m) (if out.ok then yes else no) (out.slots,out.mem)

private theorem project_visit {plan : Plan proc} (entry : initial.1.size = proc.decl.slots.length)
    (trace : Optimize.Visit (RawStep proc policy) initial pc frame) :
    plan.config.slots = frame.1.size ∧
      Optimize.Visit (Step (plan.config.graph proc)) (project plan.config.span initial.1 initial.2)
        pc (project plan.config.span frame.1 frame.2) := by
  induction trace with
  | entry => exact ⟨plan.frameSize.trans entry.symm,.entry⟩
  | next _ edge before =>
    obtain ⟨shape,visited⟩ := before
    cases edge with
    | jump atPC =>
      refine ⟨shape,.next visited ⟨.keep,?_,rfl⟩⟩
      simp [Config.graph,atPC,Config.edges]
    | op atPC executed =>
      have allowedOp : supported _ = true := (Array.all_eq_true'.mp plan.supportedProc) _ (Array.mem_of_getElem? atPC)
      obtain ⟨allowed,size⟩ := run_permits plan.config shape allowedOp executed
      refine ⟨shape.trans size.symm,.next visited ⟨_,?_,allowed⟩⟩
      simp only [Config.graph, Array.getElem?_map, atPC, Option.map_some, Option.getD_some, Config.edges]
      split <;> simp_all [Config.edges]

/-- Every word load admitted by native emission has an in-bounds index in the
    original interpreter, including frames reached through arbitrarily many
    loop iterations. Its checked failure edge is therefore unreachable. -/
theorem Plan.reference_read_in_bounds {plan : Plan proc}
    (entry : initial.1.size = proc.decl.slots.length)
    (trace : Optimize.Visit (RawStep proc policy) initial pc frame)
    (admitted : plan.admits pc owner idx = true)
    (view : readWords frame.1 owner = .ok cells) (index : readArg frame.1 idx = .ok i) :
    i.toNat < cells.size := by
  have same : owner = plan.config.span :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp admitted).1).1
  subst owner
  have bounded := plan.in_bounds (project_visit entry trace).2 admitted
  simpa only [seen index, extent view] using bounded


/-- The guard-free read performs the same assignment and takes the same
    continuation as the original checked load. -/
theorem Plan.reference_load {plan : Plan proc} (entry : initial.1.size = proc.decl.slots.length)
    (trace : Optimize.Visit (RawStep proc policy) initial pc frame)
    (admitted : plan.admits pc owner idx = true)
    (view : readWords frame.1 owner = .ok cells) (index : readArg frame.1 idx = .ok i) (dst : Nat) :
    ∃ w, cells[i.toNat]? = some w ∧ runOp policy frame.1 frame.2 (.load dst owner idx) =
      .ok ⟨true,frame.1.set! dst (some (.word w)),frame.2⟩ := by
  have inside := plan.reference_read_in_bounds entry trace admitted view index
  have found := getElem?_pos cells i.toNat inside
  exact ⟨_,found,by simp [runOp,view,index,found,bind,Except.bind,pure,Except.pure]⟩

end Vive.Values.Window
