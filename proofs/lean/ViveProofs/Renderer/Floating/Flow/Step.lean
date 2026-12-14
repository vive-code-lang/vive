-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.InstructionStep
import ViveProofs.Renderer.Floating.Flow.Division
import ViveProofs.Renderer.Floating.Flow.Truncation
import ViveProofs.Renderer.Floating.Adoption
import ViveProofs.Renderer.Floating.Flow.Tables
import ViveProofs.Renderer.Floating.Flow.Cells
import ViveProofs.Arithmetic.Floating.Sequence

/-!
# Simulation of one mixed word or IEEE instruction

At a listed control label the logical frame supplies the expected
input values and the physical store holds their C representations.
The validated block terminates in a matching return or takes a
feasible Core successor. In the latter case it preserves the entire
relation at the destination. The picked IEEE encoding is stored in
both machines and observable by subsequent comparisons on its bits.
-/

namespace ViveProofs.Renderer.Floating.Flow

open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar (Status Store)
open Vive.C.Floating (Worker Platform)
open FloatingC.Flow (Image)
open Arithmetic (AtPhysicalFrame)
open Arithmetic.Floating (Prediction Completion successor reachable_floating)
open Arithmetic.Floating.Sequence (Choose)

variable {c : Image p name symbol generated openCalls} {pc : Nat} {slots : Slots} {store : Store}

abbrev frameAt (c : Image p name symbol generated openCalls) (pc : Nat) (slots : Slots) : Frame := ⟨c.proc, pc, slots⟩

structure Here (c : Image p name symbol generated openCalls) (pc : Nat) (slots : Slots) (store : Store) : Prop where
  listed : pc ∈ c.body.pcs
  physical : AtPhysicalFrame p name c.notes (frameAt c pc slots)
  cells : Active c.proc c.worker c.body.pcs pc slots store
  narrow : WordNarrow.Frame c.proc slots

theorem ordinary_call (h : FloatingC.Flow.request? c.proc c.worker pc = some r) :
    ¬FloatingC.Flow.Projection.Plan c.proc c.worker c.body.pcs :=
  caller (FloatingC.Flow.request_spec h).1

theorem Here.callSpace (here : Here c pc slots store) (h : FloatingC.Flow.request? c.proc c.worker pc = some r) :
    Space c.places c.worker.address store slots :=
  here.cells.original (ordinary_call h)

theorem Here.inside (here : Here c pc slots store) (v : c.places dst = some x) : dst < slots.size := by
  rw [width here.physical]
  exact FloatingC.Flow.within v

theorem Here.objects {c : Image p name symbol generated} (here : Here c pc slots store) :
    Objects c.worker c.worker.address store slots :=
  (here.cells.original (fun h => h.private_ c.body.signature)).dense (indexed c.definition) c.body.signature here.physical

theorem Here.parameter {i : Nat} (here : Here c pc slots store) (hit : c.worker.params[i]? = some v) :
    Carries v.ty slots[i]? (store i) :=
  here.cells.parameter (indexed c.definition) c.body.shape.1 hit

abbrev Deterministic (choose : Choose) := ∀ pred v, choose pred v → pred.reference v

structure Move (p : Checked) (policy : RunPolicy) (choose : Choose) (m : Memory) (from_ to_ : Frame)
    (stack after : List Continuation := []) : Prop where
  allowed : Machine.Permitted p policy from_ stack m (.next to_ after m)
  canonical : Deterministic choose → Machine.advance p policy from_ stack m = .ok (.next to_ after m)

theorem Move.ordinary (run : Machine.advance p policy f stack m = .ok (.next g after m)) :
    Move p policy choose m f g stack after :=
  ⟨.ordinary run, fun _ => run⟩

private theorem extend_move (run : Machine.advance p policy f [] m = .ok (.next g [] m)) (stack : List Continuation) :
    Machine.advance p policy f stack m = .ok (.next g stack m) := by
  cases stack with
  | nil => exact run
  | cons parent rest =>
    have more := Machine.advance_stack p policy f [] m (parent :: rest)
    rw [run] at more
    exact more

theorem Move.on_stack (move : Move p policy choose m f g) (stack : List Continuation) :
    Move p policy choose m f g stack stack := by
  refine ⟨?_, fun exact_ => extend_move (move.canonical exact_) stack⟩
  cases move.allowed with
  | ordinary h => exact .ordinary (extend_move h stack)
  | scalar site effect => exact .scalar site effect

inductive Motion (c : Image p name symbol generated openCalls) (policy : RunPolicy) (choose : Choose) (m : Memory)
    (pc : Nat) (slots : Slots) : Status → Prop where
  | done {store : Store} (ret : c.proc.code[pc]? = some (.ret ok)) (here : Here c pc slots store) :
      Motion c policy choose m pc slots (.returned ok store)
  | next (instr : c.proc.code[pc]? = some ins) (edge : j ∈ Instr.successors ins)
      (source : Move p policy choose m (frameAt c pc slots) (frameAt c j next))
      (here : Here c j next final) : Motion c policy choose m pc slots (.running ⟨Vive.C.label j, final⟩)

theorem movingBounds (h : WordNarrow.Frame f.proc f.slots)
    (step : Machine.Permitted p policy f [] m (.next g [] out)) : WordNarrow.Frame g.proc g.slots := by
  cases step with
  | scalar site action =>
    cases action with
    | canonical run => exact h.op site run
    | nan => exact h.float
  | ordinary run =>
    unfold Machine.advance at run
    split at run <;> try contradiction
    split at run <;> try contradiction
    · cases run
    · cases run
    · cases run
      exact h
    · obtain ⟨values,_,after⟩ := Result.bind_ok run
      cases values with
      | none => cases after; exact h
      | some values =>
        obtain ⟨_,_,after⟩ := Result.bind_ok after
        split at after <;> cases after
    · obtain ⟨eff,raw,eq⟩ := Result.bind_ok run
      cases eq
      exact h.op (by assumption) raw

private theorem proceed (no : ¬FloatingC.Flow.Projection.Plan c.proc c.worker c.body.pcs) {j : Nat} (small : WordNarrow.Frame c.proc slots)
    (instr : c.proc.code[pc]? = some ins) (edge : j ∈ Instr.successors ins)
    (source : Move p policy choose m (frameAt c pc slots) (frameAt c j after))
    (target : j ∈ c.body.pcs ∧ AtPhysicalFrame p name c.notes (frameAt c j after) ∧
      Space c.places c.worker.address final after) :
    Motion c policy choose m pc slots (.running ⟨Vive.C.label j, final⟩) :=
  .next instr edge source ⟨target.1,target.2.1,.pure no target.2.2,movingBounds small source.allowed⟩

private theorem on_yes : y ∈ Instr.successors (.step op y z) := by simp [Instr.successors, Instr.edges]

private theorem on_no (h : Operation.canTakeFailure op) : z ∈ Instr.successors (.step op y z) := by
  simp [Instr.successors, Instr.edges, h]

open FloatingC.Flow (canRefuse Closed Widens)

private theorem assigned {f : ScalarC.Workers.Formula} (h : Closed pcs (.step (f.source dst) yes no)) :
    yes ∈ pcs := by
  cases f <;> exact h.1

private theorem compared (h : Closed pcs (.step (.cmp op a b) yes no)) :
    (if op.eval u v then yes else no) ∈ pcs := by
  split <;> first | exact h.1 | exact h.2 rfl

private theorem integer_no (ha : Arithmetic.InRange op.src a) (h : Arithmetic.meaning op a b = none) :
    canRefuse (.scalar dst (.integer op x y)) := by
  have impossible : ¬ Widens op := by
    rintro ⟨kind,lo,hi⟩
    have cast : op.fn = .cast := by split at kind <;> simp_all
    simp [Arithmetic.meaning,cast,Arithmetic.checked,Int.le_trans lo ha.1,Int.le_trans ha.2 hi] at h
  simp [canRefuse,impossible,Arithmetic.refusal_checked h]

private theorem scalar_yes (typed : Typing.WellTyped p root notes)
    (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (hit : q.code[pc]? = some (.step (.scalar dst op) yes no))
    (cover : Closed pcs (.step (.scalar dst op) yes no))
    (ran : advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,yes,after⟩ [] mem)) : yes ∈ pcs := by
  cases op <;> try exact cover.1
  rename_i op x y
  by_cases zero : FloatingC.Flow.DividesByZero op y
  · obtain ⟨_,edge,denied,_⟩ := divide_zero (policy:=policy) (mem:=mem) typed here hit zero
    have same := Except.ok.inj (ran.symm.trans denied)
    have eq : yes = no := congrArg (fun | .next f .. => f.pc | _ => 0) same
    rw [eq]
    exact cover.2 edge
  exact cover.1 zero

private theorem fp_edges (h : op.floating) (cover : Closed pcs (.step (.scalar dst op) yes no)) :
    yes ∈ pcs ∧ (Operation.canTakeFailure (.scalar dst op) → no ∈ pcs) := by
  cases op <;> first | exact cover | contradiction

private theorem ordinary (regular : ¬FloatingC.Flow.Projection.Plan c.proc c.worker c.body.pcs) (point : FloatingC.Flow.ExactPoint c.proc c.worker c.body.pcs pc) (here : Here c pc slots store) (model : Contract platform choose) :
    Motion c policy choose m pc slots (c.worker.step platform c.worker.address ⟨Vive.C.label pc, store⟩) := by
  have cells := here.cells.original regular
  obtain ⟨i, b, fetch, target, rule, covered⟩ := point
  change c.worker.fetch _ = some b at target
  have apart := separate (q := c.proc) (indexed c.definition)
  cases rule with
  | ret =>
    simp only [Worker.step, target]
    exact .done fetch here
  | @jump dst =>
    simp only [Worker.step, target, Vive.C.Floating.redirect, Option.getD_none]
    have edge : dst ∈ Instr.successors (.jump dst) := List.mem_cons_self
    refine proceed regular here.narrow fetch edge (.ordinary ?_) ⟨covered, jump c.typed here.physical fetch, cells⟩
    simp [Machine.advance, fetch, pure, Except.pure]
  | clear =>
    simp only [Worker.step,target,Vive.C.Floating.redirect,Option.getD_none]
    obtain ⟨run,after⟩ := clearing c.typed here.physical fetch
    exact proceed regular here.narrow fetch on_yes (.ordinary run) ⟨covered.1,after,cells.vacate _⟩
  | drop =>
    simp only [Worker.step,target,Vive.C.Floating.redirect,Option.getD_none]
    obtain ⟨run,after⟩ := dropping c.typed here.physical c.body.shape.1 fetch
    exact proceed regular here.narrow fetch on_yes (.ordinary run) ⟨covered.1,after,cells.vacate _⟩
  | copy take src dst kind =>
    obtain ⟨v,n,got,rep,run,after⟩ := passing c.typed here.physical c.body.shape.1 fetch
    obtain ⟨_,done,obj⟩ := copied take (host := platform) cells (apart _) src dst kind got rep target
    rw [done]
    exact proceed regular here.narrow fetch on_yes (.ordinary run) ⟨by cases take <;> exact covered.1,after,obj⟩
  | divZero zero =>
    obtain ⟨checked,edge,ran,after⟩ := divide_zero (policy:=policy) (mem:=m) c.typed here.physical fetch zero
    simp only [Worker.step,target,Vive.C.Floating.redirect,Option.getD_none]
    exact proceed regular here.narrow fetch (on_no checked) (.ordinary ran) ⟨covered.2 edge,after,cells⟩
  | @integer op dst x y yes no f types cert =>
    obtain ⟨a,b,fit,ran,after,done,obj⟩ := checked_step (policy:=policy) (mem:=m) c.typed here.physical fetch cells
      (apart _) types cert
    rw [fragment_step target done]
    cases result : Arithmetic.meaning op a b with
    | none =>
      rw [result] at ran after obj
      have edge : Operation.canTakeFailure (.scalar dst (.integer op x y)) := Arithmetic.refusal_checked result
      exact proceed regular here.narrow fetch (on_no edge) (.ordinary ran) ⟨covered.2 (integer_no fit result),after,obj⟩
    | some n =>
      rw [result] at ran after obj
      exact proceed regular here.narrow fetch on_yes (.ordinary ran) ⟨scalar_yes c.typed here.physical fetch covered ran,after,obj⟩
  | truncate src dst _ kind valid =>
    obtain ⟨ok,_,_,ran,after,done,obj⟩ := truncate_step (policy:=policy) (mem:=m)
      c.typed here.physical fetch cells (apart _) src dst kind valid
    rw [fragment_step target done]
    cases ok
    · exact proceed regular here.narrow fetch (on_no rfl) (.ordinary ran) ⟨covered.2 rfl,after,obj⟩
    · exact proceed regular here.narrow fetch on_yes (.ordinary ran) ⟨covered.1,after,obj⟩
  | plainInteger types cert =>
    obtain ⟨n,ran,after,done,obj⟩ := plain_step (policy:=policy) (mem:=m) c.typed here.physical fetch cells
      (apart _) types cert
    rw [fragment_step target done]
    exact proceed regular here.narrow fetch on_yes (.ordinary ran) ⟨scalar_yes c.typed here.physical fetch covered ran,after,obj⟩
  | boolean dst form =>
    obtain ⟨_,_,run,after,done,obj⟩ := boolean (host:=platform) c.typed here.physical fetch cells (apart _) dst form target
    rw [done]
    exact proceed regular here.narrow fetch on_yes (.ordinary run) ⟨scalar_yes c.typed here.physical fetch covered run,after,obj⟩
  | @reflexive op x ypc npc =>
    obtain ⟨u, v, lread, rread, after⟩ := comparison c.typed here.physical fetch
    cases Except.ok.inj (lread.symm.trans rread)
    have chosen : (if op.eval u u then ypc else npc) ∈ Instr.successors (.step (.cmp op x x) ypc npc) := by
      split <;> first | exact on_yes | exact on_no rfl
    have same : op.eval 0 0 = op.eval u u := by cases op <;> simp [IR.Cmp.eval]
    simp only [Worker.step, target, Vive.C.Floating.redirect, Option.getD_none, same]
    exact proceed regular here.narrow fetch chosen (.ordinary (Words.branch_advance fetch lread lread)) ⟨compared covered, after, cells⟩
  | @test x a y b op ypc npc left right =>
    obtain ⟨u, v, lread, rread, after⟩ := comparison c.typed here.physical fetch
    have chosen : (if op.eval u v then ypc else npc) ∈ Instr.successors (.step (.cmp op x y) ypc npc) := by
      split <;> first | exact on_yes | exact on_no rfl
    have tested := test (host := platform) cells left right lread rread target
    rw [tested]
    exact proceed regular here.narrow fetch chosen (.ordinary (Words.branch_advance fetch lread rread)) ⟨compared covered, after, cells⟩
  | ignore omitted =>
    simp only [Worker.step,target,Vive.C.Floating.redirect,Option.getD_none]
    obtain ⟨v,got,after⟩ := assignment c.typed here.physical fetch
    exact proceed regular here.narrow fetch on_yes (.ordinary (Words.formula_advance fetch got)) ⟨assigned covered,after,cells.skip omitted _⟩
  | assign expr place type_ =>
    obtain ⟨v, got, after⟩ := assignment c.typed here.physical fetch
    obtain ⟨final, run, obj⟩ := assign (host := platform) cells (apart _) place type_ here.narrow expr got target
    rw [run]
    exact proceed regular here.narrow fetch on_yes (.ordinary (Words.formula_advance fetch got)) ⟨assigned covered, after, obj⟩
  | @div x lhs_ y rhs_ q r small yes no lx ry first second bounds width =>
    obtain ⟨a,b,left,right,after⟩ := division c.typed here.physical fetch
    have ran := Words.Division.advance_div (graph := p) (policy := policy) (m := m) fetch left right
    have done := Words.Division.worker_eval_of (ok := Vive.C.label yes) (fail := Vive.C.label no)
      (Words.Division.limits (fun hit got => here.narrow.read bounds hit got) width left right)
      (room cells first) (room cells second)
      (Words.Division.compatible right) (outer cells lx left) (outer cells ry right)
    rw [fragment_step target done,Words.Division.effect]
    by_cases z : b = 0
    · simp only [if_pos z] at ran after ⊢
      have edge := zero_divisor (x := x) (i := q) (j := r) (right.trans (congrArg Except.ok z))
      exact proceed regular here.narrow fetch (on_no edge) (.ordinary ran) ⟨covered.2 edge,after,cells⟩
    · simp only [if_neg z] at ran after ⊢
      have first_ := saving cells (apart _) first (a/b)
      have second_ := saving first_ (apart _) second (a%b)
      exact proceed regular here.narrow fetch on_yes (.ordinary ran) ⟨covered.1 (fun fail => z ((Words.Division.compatible right).1 fail)),after,second_⟩
  | @table idx var t yes no stored place word size =>
    obtain ⟨k,read_,after⟩ := tabulated c.typed here.physical fetch
    have done := tabulation_exec (stored:=stored) (yes:=yes) (no:=no) platform cells place word size read_
    simp only [Worker.step,target,done]
    cases found : t.words[k.toNat]? with
    | none =>
      rw [found] at after
      refine proceed regular here.narrow fetch (on_no rfl) (.ordinary ?_) ⟨covered.2 rfl,after,cells⟩
      simp [Machine.advance,frameAt,fetch,runOp,read_,found,bind,Except.bind,pure,Except.pure]
    | some value =>
      rw [found] at after
      have obj := cells.install (v := .word value) (apart _) place word rfl
      refine proceed regular here.narrow fetch on_yes (.ordinary ?_) ⟨covered.1,after,obj⟩
      simp [Machine.advance,frameAt,fetch,runOp,read_,found,bind,Except.bind,pure,Except.pure]
  | fp named floating place type_ matched =>
    obtain ⟨yes,no⟩ := fp_edges floating covered
    obtain ⟨pred, _, input, _, _, preserves⟩ :=
      reachable_floating (policy := policy) (stack := []) (mem := m) c.typed here.physical fetch floating
    obtain ⟨v, choice, run⟩ :=
      matched_exec matched model (cells.inputs input named) (cells.ready place type_)
    have permit := model.allows choice
    have after := preserves v permit
    have source : Move p policy choose m (frameAt c pc slots) (successor (frameAt c pc slots) _ _ _ v) :=
      ⟨(input.permitted_iff fetch).mpr ⟨v, permit, rfl⟩, fun det => input.advance (det pred v choice) fetch⟩
    simp only [Worker.step, target, run]
    cases v with
    | none =>
      have refused := Arithmetic.Floating.Sequence.refused input permit
      exact proceed regular here.narrow fetch (on_no refused) source ⟨no refused, after, cells⟩
    | some val =>
      obtain ⟨_, _, repr, ty⟩ := produced (rs := p.records) (row := #[]) (args := #[]) input permit
      have same := Option.some.inj (type_.symm.trans ty)
      have obj := cells.install (apart _) place same repr
      rw [Option.some.inj (matched.1.symm.trans (home place))]
      exact proceed regular here.narrow fetch on_yes source ⟨yes, after, obj⟩

private theorem projected (plan : FloatingC.Flow.Projection.Plan c.proc c.worker c.body.pcs)
    (here : Here c pc slots store) : Motion c policy choose m pc slots (c.worker.step platform c.worker.address ⟨Vive.C.label pc,store⟩) := by
  obtain ⟨⟨start,visit⟩,obj⟩ := here.cells.low plan
  obtain ⟨_,_,fetch,target,rule,covered⟩ := plan.points pc here.listed
  change c.worker.fetch _ = some _ at target
  let mask := ScalarC.Low.mask c.proc c.places
  have apart := separate (q:=c.proc) (indexed c.definition)
  have carry {k : Nat} {next final ins}
      (fetch : c.proc.code[pc]? = some ins) (edge : k ∈ Instr.successors ins)
      (source : Move p policy choose m (frameAt c pc slots) (frameAt c k next))
      (listed : k ∈ c.body.pcs) (physical : AtPhysicalFrame p name c.notes (frameAt c k next))
      (raw : RawStep c.proc {} pc slots k next) (rep : Cells c.proc c.places c.worker.address final next) :
      Motion c policy choose m pc slots (.running ⟨Vive.C.label k,final⟩) :=
    .next fetch edge source ⟨listed,physical,.packed plan (visit.next raw) rep,movingBounds here.narrow source.allowed⟩
  cases rule with
  | ret =>
    simp only [Worker.step,target]
    exact .done fetch here
  | @jump k =>
    simp only [Worker.step,target,Vive.C.Floating.redirect,Option.getD_none]
    have edge : k ∈ Instr.successors (.jump k) := List.mem_cons_self
    refine carry fetch edge (.ordinary ?_) covered (jump c.typed here.physical fetch) (.jump fetch) obj
    simp [Machine.advance,frameAt,fetch,pure,Except.pure]
  | @test a x b y cmp yes no lx ry =>
    obtain ⟨u,v,left,right,after⟩ := comparison c.typed here.physical fetch
    have chosen : (if cmp.eval u v then yes else no) ∈ Instr.successors (.step (.cmp cmp a b) yes no) := by
      split <;> first | exact on_yes | exact on_no rfl
    obtain ⟨l,r⟩ := Low.compare_inputs plan.demand visit fetch left right
    rw [Cells.branch obj lx ry l r target]
    have ran : runOp {} slots {} (.cmp cmp a b) = .ok ⟨cmp.eval u v,slots,{}⟩ := by
      simp [runOp,left,right,bind,Except.bind,pure,Except.pure]
    exact carry fetch chosen (.ordinary (Words.branch_advance fetch left right)) (compared covered) after (.op fetch ran) obj
  | @write dst x e yes no f place kind expr =>
    obtain ⟨n,got,after⟩ := assignment c.typed here.physical fetch
    have inputs : Words.Readable (WordDemand.project mask slots) f := by
      intro arg mem
      obtain ⟨_,read⟩ := readable c.typed here.physical fetch arg mem
      exact ⟨_,WordDemand.project_read mask read⟩
    obtain ⟨v,value⟩ := Words.formula_reads_of inputs
    have eq := Low.project_result plan.demand visit fetch got value
    have hi := here.inside place
    change WordDemand.project mask _ = (WordDemand.project mask slots).set! dst (some (.word (WordDemand.stored mask dst v))) at eq
    rw [WordDemand.project_set] at eq
    have at_ := congrArg (fun a : Slots => a[dst]?) eq
    have same : WordDemand.stored mask dst v = WordDemand.stored mask dst n := by
      simpa [WordDemand.project,WordDemand.projectCell,Array.set!_eq_setIfInBounds,hi] using at_.symm
    obtain ⟨_,exec,packed⟩ := obj.write (host:=platform) (apart _) place kind expr value same target
    rw [exec]
    exact carry fetch on_yes (.ordinary (Words.formula_advance fetch got)) (assigned covered) after
      (.op fetch (Words.formula_run (m:={}) got)) packed

theorem step_of (point : FloatingC.Flow.Point c.proc c.worker c.body.pcs pc) (here : Here c pc slots store) (model : Contract platform choose) :
    Motion c policy choose m pc slots (c.worker.step platform c.worker.address ⟨Vive.C.label pc, store⟩) := by
  by_cases plan : FloatingC.Flow.Projection.Plan c.proc c.worker c.body.pcs
  · exact projected plan here
  exact ordinary plan (point.resolve_right (fun h => plan h.1)) here model

theorem step {c : Image p name symbol generated} (here : Here c pc slots store) (model : Contract platform choose) :
    Motion c policy choose m pc slots (c.worker.step platform c.worker.address ⟨Vive.C.label pc, store⟩) :=
  step_of (c.body.points _ here.listed) here model

end ViveProofs.Renderer.Floating.Flow
