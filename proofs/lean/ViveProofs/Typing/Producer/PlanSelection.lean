-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Preparation.Calls
import ViveProofs.Typing.Producer.TablePolicy

/-! A selected caller retains the same preservation claims on the
    argument occurrences that matter for its table analysis. Removing
    an uncalled declaration can remove other claims from the plan. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing KeyLower

structure Selection (p q : Checked) : Prop where
  records : q.records = p.records
  methods : q.methods = p.methods
  worker : ∀ b ∈ q.procs, ∃ a, p.findProc? b.decl.name = some a ∧ unhide a = unhide b

namespace Plans
open CallFrame

private theorem structural (allow : ok = true ∨ CallFrame.canRefuse op) (kept : CallFrame.keeps plan i ok op) :
    ok = true ∨ op.canTakeFailure := by
  apply allow.imp_right
  unfold CallFrame.canRefuse
  split <;> first | contradiction | exact id

private theorem live (v : CallFrame.Path code plan i point) (h : point.2 = true) : ProcFlow.Visited code point.1 := by
  induction v with
  | root mem => cases List.mem_singleton.mp mem; exact .entry
  | @step pt _ dst prior next mem ih =>
    cases Except.ok.inj next
    cases hit : code[pt.1]? with
    | none => simp [CallFrame.advance,hit] at mem
    | some ins =>
      cases ins with
      | ret _ | fault => simp [CallFrame.advance,hit] at mem
      | jump dst =>
        simp only [CallFrame.advance,hit,List.mem_singleton] at mem
        cases mem
        exact (ih h).edge hit List.mem_cons_self
      | step op y n =>
        obtain ⟨ok,allowed,rfl⟩ := step_edge hit mem
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
        have legal := structural allowed b
        apply (ih a).edge hit
        cases ok <;> simp_all [Instr.successors,Instr.edges]

def trim (q : Checked) (old : CallFrame.Plan) : CallFrame.Plan :=
  .ofList (old.toList.filter (fun k => (q.findProc? k.1).isSome))

theorem trimmed : k ∈ trim q old ↔ k ∈ old ∧ (q.findProc? k.1).isSome := by
  simp only [trim,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_filter,Std.HashSet.mem_toList]

private theorem same (keys : (q.findProc? name).isSome) :
    (trim q old).contains (name,j,side) = old.contains (name,j,side) := by
  apply Bool.eq_iff_iff.mpr
  simp only [←Std.HashSet.mem_iff_contains,trimmed,keys,and_true]

theorem preserved (targets : Packages.Preparation.Targets q) (member : b ∈ q.procs) (impl : b.LocalBody)
    (path : CallFrame.Path b.code (trim q plan) i pt) : CallFrame.Path b.code plan i pt := by
  induction path with
  | root mem => exact .root mem
  | @step point _ _ prior next mem ih =>
    cases Except.ok.inj next
    refine .step ih rfl ?_
    cases hit : b.code[point.1]? with
    | none => simp [CallFrame.advance,hit] at mem
    | some ins =>
      cases ins with
      | ret _ | fault | jump _ => simpa only [CallFrame.advance,hit] using mem
      | step op y n =>
        obtain ⟨ok,legal,rfl⟩ := step_edge hit mem
        have carried : (point.2 && CallFrame.keeps (trim q plan) i ok op) = (point.2 && CallFrame.keeps plan i ok op) := by
          cases h : point.2
          · rfl
          simp only [Bool.true_and]
          unfold CallFrame.keeps
          split <;> try rfl
          rename_i name ts args ws
          have keys := (targets b member impl name ts ⟨_,_,_,_,_,live prior h,hit⟩).2
          simp only [same keys]
        rw [carried]
        exact CallFrame.edge hit legal

end Plans

private theorem worker_mem {q : Checked} (selected : q.findProc? n = some b) : b ∈ q.procs ∧ b.decl.name = n := findDecl?_member selected

theorem Selection.body_eq (h : Selection p q) (selected : q.findProc? n = some b) : CallFrame.bodies p n = CallFrame.bodies q n := by
  obtain ⟨mem,name⟩ := worker_mem selected
  obtain ⟨a,hit,eq⟩ := h.worker b mem
  rw [name] at hit
  have body := congrArg (fun v : CheckedProc => CallFrame.body? p.methods v.decl v.code) eq
  change CallFrame.body? p.methods a.decl a.code = CallFrame.body? p.methods b.decl b.code at body
  simp only [CallFrame.bodies_eq,selected,hit,h.methods,Option.bind,body]

theorem Selection.lift (h : Selection p q) (valid : CallFrame.validates q plan) : CallFrame.validates p plan := by
  apply List.all_eq_true.mpr
  intro k mem
  have ok := List.all_eq_true.mp valid k mem
  obtain ⟨code,fetch,_⟩ := CallFrame.checks_iff.mp ok
  obtain ⟨b,sel,_⟩ := CallFrame.body_of fetch
  rw [←Checked.findProc?_eq] at sel
  simpa only [CallFrame.checks,h.body_eq sel] using ok

private theorem inspect (sel : q.findProc? n = some b) (fetch : CallFrame.bodies q n = some code) : b.LocalBody ∧ b.code = code := by
  simp only [CallFrame.bodies_eq,sel,Option.bind,CallFrame.body?] at fetch
  split at fetch <;> try contradiction
  rename_i valid
  refine ⟨?_,Option.some.inj fetch⟩
  simp only [Bool.or_eq_true,not_or,Option.not_isSome_iff_eq_none,Bool.not_eq_true] at valid
  simpa [CheckedProc.LocalBody] using valid.1.1

theorem Selection.trim (h : Selection p q) (targets : Packages.Preparation.Targets q) (valid : CallFrame.validates p plan) :
    CallFrame.validates q (Plans.trim q plan) := by
  apply List.all_eq_true.mpr
  intro k mem
  obtain ⟨old,exists_⟩ := Plans.trimmed.mp (Std.HashSet.mem_toList.mp mem)
  obtain ⟨b,sel⟩ := Option.isSome_iff_exists.mp exists_
  obtain ⟨code,fetch,kept⟩ := CallFrame.checks_iff.mp (List.all_eq_true.mp valid _ (Std.HashSet.mem_toList.mpr old))
  rw [h.body_eq sel] at fetch
  obtain ⟨impl,rfl⟩ := inspect sel fetch
  exact CallFrame.checks_iff.mpr ⟨_,fetch,fun pc side seen => kept _ _ (Plans.preserved targets (worker_mem sel).1 impl seen)⟩

theorem Selection.inferred_plan (h : Selection p q) (targets : Packages.Preparation.Targets q) (member : b ∈ q.procs) (impl : b.LocalBody) :
    Tables.Matching b.code (CallFrame.infer p) (CallFrame.infer q) := by
  apply Tables.matching
  intro pc name ts args ws y n i j side active site used mem
  let k := (name,j,side)
  have demand : CallFrame.formal k ∈ CallFrame.demands b.code := Tables.forwarded used site mem
  have exists_ := (targets b member impl name ts ⟨_,_,_,_,_,active,site⟩).2
  obtain ⟨a,found,same⟩ := h.worker b member
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  have query : CallFrame.formal k ∈ CallFrame.demands a.code := by rwa [code]
  apply Bool.eq_iff_iff.mpr
  simp only [←Std.HashSet.mem_iff_contains]
  constructor
  · intro yes
    exact (CallFrame.infer_iff member demand).mpr ⟨_,h.trim targets (CallFrame.inferred_valid p),Plans.trimmed.mpr ⟨yes,exists_⟩⟩
  intro yes
  exact (CallFrame.infer_iff (worker_mem found).1 query).mpr ⟨_,h.lift (CallFrame.inferred_valid q),yes⟩

end ViveProofs.Typing.Producer
