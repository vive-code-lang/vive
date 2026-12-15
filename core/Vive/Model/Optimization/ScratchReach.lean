import Vive.Model.Optimization.Scratch

namespace Vive.Model.Optimization.ScratchReach

open Vive.Analysis

open Language

private abbrev Code := Array (Option Statement)

/-- Transfer of a possible saved-word stack on one control-flow edge. -/
inductive Effect where
  | keep | push (slot : Nat) | pop (slot : Nat) | empty (slot : Nat) | clear

private abbrev Edges := List (Nat × Effect)
private abbrev Graph := Array (Option Edges)

private def systemEdges (yes no : Nat) : System.Op → Option Edges
  | .move .. => none
  | .save s _ => some [(yes, .push s)]
  | .restore _ s => some [(yes, .pop s), (no, .empty s)]
  | .cleanup => some [(yes, .clear)]
  | _ => some [(yes, .keep), (no, .keep)]

private def edges : Option Statement → Option Edges
  | some (.prim (.inl (.system op)) y n) => systemEdges y n op
  | some (.prim (.inl (.channel _)) y n) | some (.branch y n) => some [(y, .keep), (n, .keep)]
  | some (.jump dst) => some [(dst, .keep)]
  | some (.ret _) | none => some []
  | _ => none

private def Effect.apply (mask : Nat) : Effect → Option Nat
  | .keep => some mask
  | .push s => some (mask ||| (1 <<< s))
  | .pop s => if mask.testBit s then some mask else none
  | .empty s => some (if mask.testBit s then mask ^^^ (1 <<< s) else mask)
  | .clear => some 0

private def transfer (g : Graph) (pc mask : Nat) : List (Nat × Nat) :=
  ((g[pc]?).join.getD []).filterMap fun (dst, e) => (e.apply mask).map (dst, ·)

private def solve (g : Graph) := forward g.size 0 (· ||| ·) (transfer g)

private def rewrite (mask : Nat) : Statement → Statement
  | ins@(.prim (.inl (.system (.restore _ s))) _ no) => if mask.testBit s then ins else .jump no
  | ins => ins

private def isRestore : Option Statement → Bool
  | some (.prim (.inl (.system (.restore ..))) ..) => true
  | _ => false

private def candidate? (proc : Reach.Procedure) : Option Reach.Procedure := do
  if !proc.code.any isRestore then none else
    let g := proc.code.map edges
    if g.any Option.isNone then none else
      let table ← solve g
      let code := proc.code.zipWith (fun ins reached => reached.bind fun mask => ins.map (rewrite mask)) table
      return {proc with code}

/-- Only a single non-reentrant entry may start this analysis with every bank
    empty. Unsupported operations or an incomplete flow solution leave the
    ordinary interprocedural analysis in charge. -/
def entry? (entry : Nat) : List Reach.Procedure → Option Reach.Procedure
  | [proc] => do
    let p ← candidate? proc
    if p.id = entry ∧ p.targets = [] then some p else none
  | _ => none

theorem entry?_shape (accepted : entry? entry kept = some p) : p.id = entry ∧ p.targets = [] := by
  cases kept with
  | nil => contradiction
  | cons proc rest =>
    cases rest with
    | cons => contradiction
    | nil =>
      simp only [entry?, Option.bind_eq_bind, Option.bind_eq_some] at accepted
      obtain ⟨candidate, _, result⟩ := accepted
      split at result
      · cases result
        assumption
      · contradiction


open System


def Live (x : State) (i : Nat) : Prop := ∃ r, x[i]? = some r ∧ r.saved ≠ []

private theorem live_value (h : Live (putValue x d v) i) : Live x i := by
  obtain ⟨r, atSlot, hasWords⟩ := h
  by_cases eq : d = i
  · subst d
    simp only [putValue, List.getElem?_modify_eq, Option.map_eq_some] at atSlot
    obtain ⟨before, hit, rfl⟩ := atSlot
    exact ⟨before, hit, hasWords⟩
  · exact ⟨r, by simpa [putValue, List.getElem?_modify_ne _ _ eq] using atSlot, hasWords⟩

private theorem live_word (h : Live (putWord x d v) i) : Live x i :=
  live_value (v := .word v) h

private theorem live_writes (writes : List (Nat × Val)) (h : Live (overwrite writes x) i) : Live x i := by
  induction writes generalizing x with
  | nil => exact h
  | cons first rest ih => exact live_value (ih h)

private theorem live_set (atSlot : x[s]? = some before)
    (h : Live (x.set s out) i) (updated : out.saved ≠ [] → before.saved ≠ []) : Live x i := by
  obtain ⟨r, hit, words⟩ := h
  by_cases eq : s = i
  · subst s
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp atSlot).choose] at hit
    cases hit
    exact ⟨before, atSlot, updated words⟩
  · exact ⟨r, by simpa [List.getElem?_set_ne eq] using hit, words⟩

private theorem view_saved (hr : runView? p r env = some out) : out.saved = r.saved := by
  unfold runView? at hr
  split at hr
  · split at hr
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some'.mp hr
      rfl
    · contradiction
  · contradiction

private theorem alloc_saved {r out : Row} (h : r.alloc? n = some out) : out.saved = r.saved := by
  cases h; rfl

private theorem grow_saved {r out : Row} (h : r.grow? n = some out) : out.saved = r.saved := by
  cases val : r.val <;> simp [Row.grow?, val] at h
  cases h; rfl

private theorem write_saved {r out : Row} (h : r.write? i v = some out) : out.saved = r.saved := by
  cases val : r.val <;> simp [Row.write?, val] at h
  obtain ⟨_, rfl⟩ := h; rfl

private theorem close_saved {r out : Row} (h : r.close? = some out) : out.saved = r.saved := by
  cases val : r.val <;> simp [Row.close?, val] at h
  cases h; rfl

private theorem copy_saved {r out : Row} (h : r.copy? src d s n = some out) : out.saved = r.saved := by
  obtain ⟨_, _, _, _, rfl⟩ := copy_owner h; rfl

private theorem carry_saved {r out : Row} (h : out.saved = r.saved) :
    out.saved ≠ [] → r.saved ≠ [] := h ▸ id

theorem cleanup_empty (step : exec .cleanup x env = some (b,y)) : ¬ Live y i := by
  cases step
  rintro ⟨r, hit, live⟩
  rw [List.getElem?_map] at hit
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some'.mp hit
  exact live rfl

theorem restore_live (step : exec (.restore d s) x env = some (true,y)) : Live x s := by
  simp only [exec, Option.bind_eq_bind, Option.bind_eq_some] at step
  obtain ⟨row, hit, step⟩ := step
  refine ⟨row, hit, ?_⟩
  intro empty
  simp [Row.restore?, empty] at step

theorem restore_failed (step : exec (.restore d s) x env = some (false,y)) :
    y = x ∧ ¬ Live y s := by
  simp only [exec, Option.bind_eq_bind, Option.bind_eq_some] at step
  obtain ⟨row, hit, step⟩ := step
  cases popped : row.restore? with
  | none =>
    simp [popped] at step
    subst y
    refine ⟨rfl, ?_⟩
    rintro ⟨other, atSlot, nonempty⟩
    cases hit.symm.trans atSlot
    cases words : row.saved with
    | nil => exact nonempty words
    | cons => simp [Row.restore?, words] at popped
  | some p => cases p; simp [popped] at step

theorem save_succeeds (step : exec (.save s a) x env = some (b,y)) : b = true := by
  simp only [exec, Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq] at step
  obtain ⟨_, _, _, _, step⟩ := step
  cases step; rfl

theorem live_source (notMove : ∀ s d, op ≠ Op.move s d) (step : exec op x env = some (b,y))
    (live : Live y i) : Live x i ∨ ∃ a, op = Op.save i a ∧ b = true := by
  cases op with
  | variant v =>
    obtain ⟨⟨arm,writes⟩,_,eq⟩ := Option.map_eq_some.mp step
    cases eq
    exact .inl (live_writes writes live)
  | move s d => exact False.elim (notMove s d rfl)
  | cleanup => exact False.elim (cleanup_empty step live)
  | set | ctz | bin | test | allocate | clear | grow | load | store | copy | release | views =>
    left
    simp only [exec, Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq] at step
    repeat' first
      | (guard_hyp step : ∃ _, _; obtain ⟨_, hr, step⟩ := step)
      | split at step
      | contradiction
    all_goals try
      simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq] at step
      repeat' (guard_hyp step : ∃ _, _; obtain ⟨_, hr, step⟩ := step)
    all_goals cases step
    all_goals first
      | exact live
      | exact live_word live
      | refine live_set (by assumption) live ?_
    all_goals first
      | exact id
      | exact carry_saved (alloc_saved (by assumption))
      | exact carry_saved (grow_saved (by assumption))
      | exact carry_saved (write_saved (by assumption))
      | exact carry_saved (close_saved (by assumption))
      | exact carry_saved (copy_saved (by assumption))
      | exact carry_saved (view_saved (by assumption))
  | save s a =>
    simp only [exec, Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq] at step
    obtain ⟨r, _, v, _, step⟩ := step
    cases step
    by_cases eq : s = i
    · subst s; exact .inr ⟨a,rfl,rfl⟩
    · obtain ⟨out, hit, words⟩ := live
      exact .inl ⟨out, by simpa [List.getElem?_set_ne eq] using hit, words⟩
  | restore d s =>
    simp only [exec, Option.bind_eq_bind, Option.bind_eq_some] at step
    obtain ⟨r, hit, step⟩ := step
    split at step
    · cases step; exact .inl live
    · rename_i v out popped
      cases step
      refine .inl (live_set hit (live_word live) ?_)
      intro _ empty
      simp [Row.restore?, empty] at popped

theorem rawSystem {g : Standard.Shared bits}
    (ran : (Standard.runtime cap tk).prim (.inl (.system op)) x g ev = some (.next b y g')) :
    exec op x.1.1 ev.1.1 = some (b,y.1.1) := by
  obtain ⟨⟨rows,ch⟩,rest⟩ := x
  obtain ⟨⟨⟨⟩,queue⟩,world⟩ := g
  obtain ⟨⟨env,io⟩,event⟩ := ev
  cases raw : exec op rows env with
  | none => simp [Standard.runtime, Link.left_effect, LinkProgram.runtime, System.runtime, raw] at ran
  | some p =>
    cases p with | mk arm out =>
      simp [Standard.runtime, Link.left_effect, LinkProgram.runtime, System.runtime, raw] at ran
      obtain ⟨rfl,rfl,rfl⟩ := ran
      rfl

theorem rawChannel {g : Standard.Shared bits}
    (ran : (Standard.runtime cap tk).prim (.inl (.channel op)) x g ev = some (.next b y g')) :
    y.1.1 = x.1.1 := by
  obtain ⟨⟨rows,ch⟩,rest⟩ := x
  obtain ⟨⟨⟨⟩,queue⟩,world⟩ := g
  obtain ⟨⟨env,io⟩,event⟩ := ev
  cases raw : (Channel.runtime cap).prim op ch queue io with
  | none => simp [Standard.runtime, Link.left_effect, Link.right_effect, LinkProgram.runtime, raw] at ran
  | some effect =>
    cases effect <;> simp [Standard.runtime, Link.left_effect, Link.right_effect, LinkProgram.runtime, raw] at ran
    obtain ⟨rfl,rfl,rfl⟩ := ran
    rfl

private def Effect.permits : Effect → State → State → Prop
  | .keep, x,y => ∀ i, Live y i → Live x i
  | .push s, x,y => ∀ i, Live y i → Live x i ∨ i = s
  | .pop s, x,y => Live x s ∧ ∀ i, Live y i → Live x i
  | .empty s, x,y => (¬ Live y s) ∧ ∀ i, Live y i → Live x i
  | .clear, _,y => ∀ i, ¬ Live y i

private def Covered (mask : Nat) (x : State) := ∀ i, Live x i → mask.testBit i = true

private theorem effect_sound {e : Effect} (fit : Covered mask x) (step : e.permits x y) :
    ∃ out, e.apply mask = some out ∧ Covered out y := by
  cases e with
  | keep => exact ⟨_,rfl,fun i hi => fit i (step i hi)⟩
  | push s =>
    refine ⟨_,rfl,?_⟩
    intro i hi
    rcases step i hi with old | rfl
    · simp [fit i old]
    · simp [Nat.one_shiftLeft, Nat.testBit_two_pow_self]
  | pop s => exact ⟨_,by simp [Effect.apply,fit s step.1],fun i hi => fit i (step.2 i hi)⟩
  | empty s =>
    refine ⟨_,rfl,?_⟩
    intro i hi
    have ne : s ≠ i := fun eq => step.1 (eq ▸ hi)
    have old := fit i (step.2 i hi)
    split <;> simp [Nat.one_shiftLeft,Nat.testBit_two_pow,ne,old]
  | clear => exact ⟨_,rfl,fun i hi => (step i hi).elim⟩

/-- The row-state projection of local control transfers through the selected
    instructions. A live word stack must be covered on every executable visit. -/
private def Step (g : Graph) (pc : Nat) (x : State) (dst : Nat) (y : State) :=
  ∃ e, (dst,e) ∈ (g[pc]?).join.getD [] ∧ e.permits x y

private theorem on_visit (solved : solve g = some table) (fresh : ∀ i, ¬ Live x₀ i)
    (trace : Visit (Step g) x₀ pc x) : ∃ mask, (table[pc]?).join = some mask ∧ Covered mask x := by
  refine facts_on_visit solved (fun i hi => (fresh i hi).elim) ?_ ?_ trace
  · intro old out y joined fit i hi
    have eq := congrArg (fun n : Nat => n.testBit i) (beq_iff_eq.mp joined)
    simpa [fit i hi] using eq.symm
  · intro src old x dst y fit step
    obtain ⟨e, member, permitted⟩ := step
    obtain ⟨out, transferred, valid⟩ := effect_sound fit permitted
    exact ⟨out, List.mem_filterMap.mpr ⟨(dst,e), member, by simp [transferred]⟩, valid⟩

private theorem keep_arm (yes no : Nat) (b : Bool) :
    (pick (yes,no) b, Effect.keep) ∈ [(yes,.keep),(no,.keep)] := by
  cases b <;> simp [pick]

private theorem system_edge {op : System.Op} (accepted : systemEdges yes no op = some es)
    (raw : exec op x env = some (b,y)) :
    ∃ e, (pick (yes,no) b,e) ∈ es ∧ e.permits x y := by
  cases op with
  | move => cases accepted
  | save s a =>
    cases accepted
    cases save_succeeds raw
    refine ⟨.push s, by simp [pick], ?_⟩
    intro i live
    rcases live_source (by intros _ _ h; cases h) raw live with old | ⟨_, h, _⟩
    · exact .inl old
    · cases h; exact .inr rfl
  | cleanup =>
    cases accepted
    have ok : b = true := by cases raw; rfl
    cases ok
    exact ⟨.clear, by simp [pick], fun _ => cleanup_empty raw⟩
  | restore d s =>
    cases accepted
    have carry (i : Nat) (live : Live y i) : Live x i :=
      (live_source (by intros _ _ h; cases h) raw live).resolve_right
        (by rintro ⟨_, h, _⟩; cases h)
    cases b with
    | true => exact ⟨.pop s, by simp [pick], restore_live raw, carry⟩
    | false => exact ⟨.empty s, by simp [pick], (restore_failed raw).2, carry⟩
  | variant | set | ctz | bin | test | allocate | grow | load | store | copy | release | clear | views =>
    cases accepted
    refine ⟨.keep, keep_arm .., ?_⟩
    intro i live
    exact (live_source (by intros _ _ h; cases h) raw live).resolve_right
      (by rintro ⟨_, h, _⟩; cases h)

private theorem dispatch_edge {g : Standard.Shared bits} (accepted : edges (some ins) = some es)
    (took : dispatch (Standard.runtime cap tk) turn fn pc x g ins = some (.active fn dst y,h)) :
    (dst = pc ∧ y.1.1 = x.1.1) ∨ ∃ e, (dst,e) ∈ es ∧ e.permits x.1.1 y.1.1 := by
  cases ins with
  | step op yes no =>
    cases ran : (Standard.runtime cap tk).prim op x g turn.env with
    | none => simp [dispatch,ran] at took
    | some eff =>
      cases eff with
      | wait =>
        simp [dispatch,ran] at took
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := took
        exact .inl ⟨rfl,rfl⟩
      | next b z q =>
        simp [dispatch,ran] at took
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := took
        cases op with
        | inr => cases accepted
        | inl op =>
          cases op with
          | sendWord | recvWord => cases accepted
          | system op => exact .inr (system_edge accepted (rawSystem ran))
          | channel op =>
            cases accepted
            refine .inr ⟨.keep, keep_arm .., ?_⟩
            intro i live
            simpa only [rawChannel ran] using live
  | jump to =>
    cases accepted
    simp [dispatch] at took
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := took
    exact .inr ⟨.keep, by simp, fun _ live => live⟩
  | branch yes no =>
    cases accepted
    simp [dispatch] at took
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := took
    exact .inr ⟨.keep, keep_arm .., fun _ live => live⟩
  | ret => simp [dispatch] at took
  | call | tail | fork => cases accepted

/-- Reachable row states of the checked local instructions, including any
    number of waits on a channel. -/
inductive Execution (code : Array (Option Statement)) (x₀ : State) : Nat → State → Prop where
  | entry : Execution code x₀ 0 x₀
  | next {bits pc : Nat} {ins : Statement} {cap : Nat} {tk : Publish.Ticket bits}
      {turn : Turn Standard.Event} {fn dst : Nat} {x y : Standard.Local} {g h : Standard.Shared bits}
      (prior : Execution code x₀ pc x.1.1) (atPC : code[pc]? = some (some ins))
      (took : dispatch (Standard.runtime cap tk) turn fn pc x g ins = some (.active fn dst y,h)) :
      Execution code x₀ dst y.1.1

private theorem project {code : Code} (supported : (code.map edges).any Option.isNone = false)
    (run : Execution code x₀ pc rows) : Visit (Step (code.map edges)) x₀ pc rows := by
  induction run with
  | entry => exact .entry
  | @next _ pc ins cap tk turn fn dst x y g h prior atPC took ih =>
    have hit : (code.map edges)[pc]? = some (edges (some ins)) := by simp [Array.getElem?_map, atPC]
    cases kind : edges (some ins) with
    | none =>
      rw [kind] at hit
      have present := Array.mem_of_getElem? hit
      have anyTrue : (code.map edges).any Option.isNone = true := Array.any_eq_true'.mpr ⟨_, present, rfl⟩
      rw [supported] at anyTrue
      contradiction
    | some es =>
      obtain ⟨rfl, same⟩ | ⟨e, member, valid⟩ := dispatch_edge kind took
      · exact same ▸ ih
      · refine .next ih ⟨e, ?_, valid⟩
        simpa [hit, kind] using member

private theorem candidate_on_visit (accepted : candidate? proc = some out)
    (fresh : ∀ i, ¬ Live x₀ i) (visited : Execution proc.code x₀ pc x)
    (present : proc.code[pc]? = some (some stmt)) :
    ∃ mask, Covered mask x ∧ out.code[pc]? = some (some (rewrite mask stmt)) := by
  unfold candidate? at accepted
  split at accepted
  · contradiction
  · dsimp only at accepted
    split at accepted
    · contradiction
    · rename_i supported
      simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨table, solved, rfl⟩ := accepted
      obtain ⟨mask, found, valid⟩ := on_visit solved fresh (project (Bool.eq_false_iff.mpr supported) visited)
      refine ⟨mask, valid, ?_⟩
      exact Array.getElem?_zipWith_eq_some.mpr ⟨some stmt, some mask, present, Option.join_eq_some.mp found, rfl⟩

private theorem dispatch_empty {x : Standard.Local} {g : Standard.Shared bits}
    (rowAt : x.1.1[s]? = some (r : Row)) (empty : r.saved = []) :
    dispatch (Standard.runtime cap tk) turn fn pc x g (.prim (.inl (.system (.restore d s))) yes no) =
      dispatch (Standard.runtime cap tk) turn fn pc x g (.jump no) := by
  obtain ⟨⟨rows,ch⟩,rest⟩ := x
  obtain ⟨⟨⟨⟩,queue⟩,world⟩ := g
  obtain ⟨path, choice, ⟨⟨env,io⟩,event⟩⟩ := turn
  have raw : exec (.restore d s) rows env = some (false,rows) := Scratch.empty_restore rowAt empty
  simp [dispatch,Standard.runtime,Link.runtime,LinkProgram.runtime,System.runtime,Link.left_effect,raw,pick] <;> rfl

/-- On every executable visit from an empty activation, the emitted local
    instruction takes the same complete machine step. The source's type
    checker supplies a row for each restore operand. -/
theorem entry?_on_visit {proc out : Reach.Procedure} {x : Standard.Local} {g : Standard.Shared bits}
    (accepted : entry? entry [proc] = some out) (fresh : ∀ i, ¬ Live x₀ i)
    (visited : Execution proc.code x₀ pc x.1.1) (present : proc.code[pc]? = some (some stmt))
    (rows : ∀ d s yes no, stmt = .prim (.inl (.system (.restore d s))) yes no → ∃ r, x.1.1[s]? = some r) :
    ∃ ins, out.code[pc]? = some (some ins) ∧
      dispatch (Standard.runtime cap tk) turn fn pc x g ins = dispatch (Standard.runtime cap tk) turn fn pc x g stmt := by
  simp only [entry?, Option.bind_eq_bind, Option.bind_eq_some] at accepted
  obtain ⟨candidate, selected, h⟩ := accepted
  split at h <;> try contradiction
  cases h
  obtain ⟨mask, valid, atOutput⟩ := candidate_on_visit selected fresh visited present
  refine ⟨_, atOutput, ?_⟩
  unfold rewrite
  split <;> try rfl
  split <;> try rfl
  rename_i dst src yes no empty
  obtain ⟨r, atSource⟩ := rows dst src yes no rfl
  apply (dispatch_empty atSource ?_).symm
  by_cases h : r.saved = []
  · exact h
  · exact (empty (valid src ⟨r,atSource,h⟩)).elim

theorem grants_fresh (grants : Vive.Runtime.Service.Grants) (id s : Nat) : ¬ Live (grants.initial id).1.1 s := by
  rintro ⟨r, hit, live⟩
  exact live (Scratch.grants_empty grants id (List.mem_of_getElem? hit))

theorem export_fresh {p : Model.Scheduler.Checked} (e : BufferExport.Entry p) (words : Array Word) (s : Nat) :
    ¬ Live (e.initial words).1.1 s := by
  rintro ⟨r, hit, live⟩
  exact live (Scratch.export_empty e (List.mem_of_getElem? hit))

end Vive.Model.Optimization.ScratchReach
