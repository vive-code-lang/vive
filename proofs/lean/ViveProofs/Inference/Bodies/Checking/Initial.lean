-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Checking.Run
import ViveProofs.Inference.Bodies.Checking.Profile

/-! Each initial anchor belongs to a written source or inherited
    position. The ordinary syntax picks exactly the declared
    procedure when the private pass probes a call. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification declarations preparedLanguage)
variable {checker : BodyChecker} {work : Array Work} {env : TypeEnv} {ts : Headers.Templates}
variable (prep : prepare work env ext ts = .ok checker)
include prep

theorem selected (ok : Allowed (specification work env ts) n) : Selected (preparedLanguage checker.problem) n := by
  obtain ⟨single,named,plan,hit⟩ := ok.source
  rw [←Headers.prepared_schema prep] at single named hit
  change (checker.problem.signatures[n.text]?).map _ = some plan at hit
  obtain ⟨f,key,_⟩ := Option.map_eq_some.mp hit
  exact ⟨(Headers.unambiguous_eq (Headers.prepared_tags prep) n) ▸ single,f,(Headers.procedure ..).mpr ⟨named,key⟩⟩

theorem scanned_with (shapes : Persistence.Shapes work.toList)
    (body_ : ∀ w ∈ work, ∃ xs, w.function.body = .statements xs ∧ Blocks.Forms allow env xs)
    (choose : ∀ n, allow n → SupportedHead (Ordinary env) (preparedLanguage checker.problem) n)
    (boolean_ : Ordinary env boolTy) : ReadsForms (preparedLanguage checker.problem) (declarations work) := by
  intro d mem xs f body old
  obtain ⟨w,hit,rfl⟩ := Array.mem_map.mp mem
  obtain ⟨ys,form,syntax_⟩ := body_ w hit
  obtain ⟨code,_⟩ := (Headers.participant_iff ..).mp body
  have decl := shapes w (Array.mem_toList.mpr hit)
  have src : Headers.code w.decl = some ys := by simp [Headers.code,decl,form]
  cases Option.some.inj (src.symm.trans code)
  have env_ : (preparedLanguage checker.problem).calls.env = env := (Headers.prepared prep).env
  exact scan (env_.symm ▸ syntax_) (env_.symm ▸ choose) (env_.symm ▸ boolean_)

variable (distinct : Setup.Distinct work) (wrote : Setup.OrdinaryAnswers env (Setup.Declared (specification work env ts)))
include distinct wrote

theorem initial_types : Within (Ordinary env) checker.problem.store.forest := by
  intro i t src
  have catalog := (Headers.prepared prep).catalog
  change Headers.raw checker.problem.store i = some t at src
  have b := Setup.bound checker.problem.store (by rw [catalog.frame.read]; exact src)
  obtain ⟨a,ref⟩ := (Setup.covered prep distinct).address b
  have ans : Headers.slot (Headers.index checker.problem) a = some (some t) :=
    (Headers.reference_iff ..).mpr ⟨i,ref,src⟩
  rw [(Headers.prepared prep).rows] at ans
  exact wrote.2 a t ans

variable (tested : ReadsForms (preparedLanguage checker.problem) (declarations work))
include tested

theorem reports_with : Within (Ordinary env) (PrivateInputs.discover checker.problem (declarations work)) := by
  have e : checker.problem.env = env := (Headers.prepared prep).env
  rw [←e]
  exact discovery tested (e.symm ▸ initial_types prep distinct wrote)

theorem ordinary_with (load : privateInputs (declarations work) checker.problem = .ok () z) :
    Setup.OrdinaryAnswers env (Setup.Known z) := by
  refine ⟨wrote.1,?_⟩
  intro addr ty read
  obtain ⟨i,ref,hit⟩ := Option.bind_eq_some.mp read
  have cat := (Headers.prepared prep).catalog
  rw [(Setup.installation cat load).ref] at ref
  have seen : Discovery.Obtains checker.problem (declarations work) i ty := ⟨z,load,hit⟩
  rcases (cat.frame.obtains (cat.slot_bound ref)).mp seen with src|⟨_,_,err⟩
  · exact initial_types prep distinct wrote i ty src
  · exact (reports_with prep distinct wrote tested).report err

omit distinct wrote tested

variable {r : Bool} (h : Plain (specification work env ts) work r)
include h

theorem scanned : ReadsForms (preparedLanguage checker.problem) (declarations work) :=
  scanned_with prep h.2 (fun _ m => h.1.grammar m) (fun _ a => .inl (selected prep a)) h.1.written.1

theorem initial : Within (Ordinary env) checker.problem.store.forest :=
  initial_types prep h.1.distinct h.1.written

theorem reports : Within (Ordinary env) (PrivateInputs.discover checker.problem (declarations work)) :=
  reports_with prep h.1.distinct h.1.written (scanned prep h)

theorem ordinary (load : privateInputs (declarations work) checker.problem = .ok () z) :
    Setup.OrdinaryAnswers env (Setup.Known z) :=
  ordinary_with prep h.1.distinct h.1.written (scanned prep h) load

end ViveProofs.Inference.Bodies.Checking
