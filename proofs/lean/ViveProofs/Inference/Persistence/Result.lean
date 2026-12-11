-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Parameters
import ViveProofs.Inference.Headers.Prepared

/-! The result type supplied to an authored procedure’s body is its
    published return type. This statement follows actual checked
    functions through private discovery, every generated body,
    solving, instance expansion and finalization. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Sequence finish_row work_iff)
open Vive.Core.Result (bind_ok)

/-- The emitting pass has used the final return type to check the
    body in the original type environment. -/
def BodyResult (env : TypeEnv) (f : CheckedFunction) :=
  ∃ (row : Inferred) (sig : Signature) (first last : Problem),
    row.work.decl = f.decl ∧ row.work.path = f.path ∧ f.decl.value = .function row.work.function ∧
    first.env = env ∧ Reads (row.work.generate sig f.result) first row last

def PublishedPolicy (env : TypeEnv) (f : CheckedFunction) :=
  ∃ fn, f.decl.value = .function fn ∧ InputPolicy env f.decl fn f.params.size
    (fun i t => f.params[i]?.map Prod.snd = some t) f.result

theorem emit_body (ok : Reads (Instances.emit plan ts row) q f z)
    (built : Original row.work.decl.name.text → Built row q) (orig : Original f.decl.name.text) :
    BodyResult q.env f ∧ PublishedPolicy q.env f := by
  unfold Instances.emit at ok
  obtain ⟨out, _, emit, ret⟩ := (reads_bind ..).mp ok
  have fields := finish_row emit
  have source : out.decl = row.work.decl := fields.decl
  have path : out.path = row.work.path := fields.path
  cases ret
  change Original out.decl.name.text at orig
  obtain ⟨shape, start, last, t, env, known_, read⟩ := built (source ▸ orig)
  have eq : out.result = t := result_stable emit known_.1
  refine ⟨⟨row, _, start, last, source.symm, path.symm, source.symm ▸ shape, env, eq.symm ▸ read⟩, ?_⟩
  change PublishedPolicy q.env out
  refine ⟨row.work.function, source.symm ▸ shape, ?_⟩
  have later := (finish_keeps _).success emit
  have entry := known_.grow later.env later.store
  have params := (finish_recorded emit).params
  unfold header at params
  rw [source, later.signatures] at params
  change Parameters _ (signature q row.work).params.toList _ at params
  have slots (i) (b : i < (signature q row.work).params.size) (ty) := congrArg (· = some ty) (params.slot i b)
  have val := (policy_iff (input := fun i t => out.params[i]?.map Prod.snd = some t)
    (fun i b ty => Iff.of_eq (slots i b ty))).mp entry
  have allowed := val.2
  simp only [facts, later.env, params.size] at allowed
  rw [eq, source]
  exact allowed

theorem emit_result (ok : Reads (Instances.emit plan ts row) q f z)
    (built : Original row.work.decl.name.text → Built row q) (orig : Original f.decl.name.text) :
    BodyResult q.env f := (emit_body ok built orig).1

def Produced (env : TypeEnv) (fs : List CheckedFunction) :=
  ∀ f ∈ fs, Original f.decl.name.text → BodyResult env f ∧ PublishedPolicy env f

def AllRecorded (q : Problem) (fs : List CheckedFunction) := ∀ f ∈ fs, Recorded q f

private theorem emit_results (read : Sequence (Instances.emit plan ts) rows q fs z) (built : Bodies q rows) :
    Progress q z ∧ AllRecorded z fs ∧ Produced q.env fs := by
  induction read with
  | nil => exact ⟨.refl _, by simp [AllRecorded], by simp [Produced]⟩
  | cons read _ ih =>
    have one := (emit_keeps ..).success read
    have first := emit_body read (built _ (.head _))
    obtain ⟨rest, known_, valid⟩ := ih fun row mem source => (built _ (.tail _ mem) source).grow one.across source
    rw [one.env] at valid
    have values := (emit_recorded read).grow rest
    refine ⟨one.then rest, ?_, ?_⟩
    · intro f mem
      rcases List.mem_cons.mp mem with rfl | more
      · exact values
      · exact known_ _ more
    intro f mem
    rcases List.mem_cons.mp mem with rfl | more
    · exact first
    · exact valid _ more

theorem solve_group (shape : Shapes work.toList)
    (ok : Reads (solveGroup units work ts pub) q (fs, names) z) :
    ∃ u, Reads (privateInputs (work.map (·.decl))) q () u ∧ Across u z ∧
      AllRecorded z fs.toList ∧ Produced q.env fs.toList := by
  unfold solveGroup at ok
  obtain ⟨_, u, init, ok⟩ := (reads_bind ..).mp ok
  obtain ⟨rows, _, inputs, ok⟩ := (reads_bind ..).mp ok
  obtain ⟨_, _, solved, ok⟩ := (reads_bind ..).mp ok
  obtain ⟨plan, _, walk, ok⟩ := (reads_bind ..).mp ok
  obtain ⟨_, _, used, ok⟩ := (reads_bind ..).mp ok
  obtain ⟨out, _, collect, ok⟩ := (reads_bind ..).mp ok
  cases ok
  have seed := (privateInputs_keep _).success init
  obtain ⟨generated, valid⟩ := bodies (Sequence.array inputs) shape
  have fixed := solve_keeps.success solved
  have loop := expanded walk
  have checked := Preserving.success (by simp only [Std.HashMap.forIn_eq_forIn_toList]; retains_types) used
  have before := (generated.then fixed).across.then (loop.across.then checked.across)
  have ready := (loop.built (valid.grow fixed.across)).grow checked.across
  obtain ⟨after_, known_, outputs⟩ := emit_results (Sequence.array collect) ready
  rw [before.env, seed.env] at outputs
  exact ⟨u, init, before.then after_.across, known_, outputs⟩

theorem prepared_rows (ok : checkPrepared units env ext pub = .ok result) :
    let work := workList units
    ∃ ts checker u z, Templates.collect units env pub = .ok ts ∧ prepare work env ext ts = .ok checker ∧
      Reads (privateInputs (work.map (·.decl))) checker.problem () u ∧ Across u z ∧
      AllRecorded z result.functions.toList ∧ Produced env result.functions.toList := by
  unfold checkPrepared at ok
  obtain ⟨ts, templates, ok⟩ := bind_ok ok
  obtain ⟨checker, prep, ok⟩ := bind_ok ok
  obtain ⟨⟨⟨fs, names⟩, z⟩, solved, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  have shapes : Shapes (workList units).toList :=
    fun w mem => ((work_iff units w).mp (Array.mem_toList.mp mem)).function
  obtain ⟨u, init, more, known_, all⟩ := solve_group shapes (ViveProofs.Parser.finish_iff.mp solved)
  have same : checker.problem.env = env := (Headers.prepared prep).env
  rw [same] at all
  exact ⟨ts, checker, u, z, templates, prep, init, more, known_, all⟩

/-- An ordinary name lies outside the namespace reserved for generated
    instances. Its result at body generation agrees with the checked
    function, under the actual environment originally supplied. -/
theorem checkPrepared_result (ok : checkPrepared units env ext pub = .ok out)
    (mem : f ∈ out.functions) (orig : Original f.decl.name.text) : BodyResult env f := by
  obtain ⟨_, _, _, _, _, _, _, _, _, all⟩ := prepared_rows ok
  exact (all f (Array.mem_toList.mpr mem) orig).1

/-- All emitted ordinary contracts satisfy the policies on private
    view inputs and omitted results, independent of the body grammar
    and the way discovery obtained their types. -/
theorem checkPrepared_policy (ok : checkPrepared units env ext pub = .ok out)
    (mem : f ∈ out.functions) (orig : Original f.decl.name.text) : PublishedPolicy env f := by
  obtain ⟨_, _, _, _, _, _, _, _, _, all⟩ := prepared_rows ok
  exact (all f (Array.mem_toList.mpr mem) orig).2

theorem PublishedPolicy.resource (h : PublishedPolicy env f) (shape : f.decl.value = .function fn)
    (view : Discovery.ViewHeader f.decl fn) (i : Nat) (b : i < fn.params.size)
    (omitted : fn.params[i].type = none) (mode : fn.params[i].mode = .view)
    (actual : f.params[i]? = some (name, ty)) : Discovery.Retained env ty := by
  obtain ⟨g, declared, views, _⟩ := h
  cases DeclValue.function.inj (declared.symm.trans shape)
  obtain ⟨value, hit, keep⟩ := views view i b (Array.getElem?_eq_some_iff.mp actual).1 omitted mode
  rw [actual] at hit
  have eq : ty = value := Option.some.inj hit
  exact eq.symm ▸ keep

theorem PublishedPolicy.values (h : PublishedPolicy env f) (shape : f.decl.value = .function fn)
    (missing : InferredResult env f.decl fn) :
    ValueResult env f.decl f.result ∧ ∀ i (b : i < fn.params.size) (h : i < f.params.size),
      fn.params[i].mode = .value → Discovery.Copyable env f.params[i].2 := by
  obtain ⟨g, declared, _, input⟩ := h
  cases DeclValue.function.inj (declared.symm.trans shape)
  obtain ⟨result, params⟩ := input missing
  refine ⟨result, ?_⟩
  intro i b inside mode
  obtain ⟨t, hit, ok⟩ := params i b inside mode
  rw [Array.getElem?_eq_getElem inside] at hit
  have eq : f.params[i].2 = t := Option.some.inj hit
  exact eq.symm ▸ ok

theorem checkProgram_policy (ok : checkProgram units imports = .ok out) :
    ∃ env, environment units imports = .ok env ∧
      ∀ f ∈ out.functions, Original f.decl.name.text → PublishedPolicy env f := by
  obtain ⟨env, initial, checked⟩ := bind_ok ok
  exact ⟨env, initial, fun _ mem orig => checkPrepared_policy checked mem orig⟩

end ViveProofs.Inference.Persistence
