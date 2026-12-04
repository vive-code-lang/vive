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

variable {r : Bool} (h : Plain (specification work env ts) work r)
include h

theorem scanned : ReadsForms (preparedLanguage checker.problem) (declarations work) := by
  intro d mem xs f body old
  obtain ⟨w,hit,rfl⟩ := Array.mem_map.mp mem
  obtain ⟨ys,form,syntax_⟩ := h.1.grammar hit
  obtain ⟨code,_⟩ := (Headers.participant_iff ..).mp body
  have decl := h.2 w (Array.mem_toList.mpr hit)
  have src : Headers.code w.decl = some ys := by simp [Headers.code,decl,form]
  cases Option.some.inj (src.symm.trans code)
  have env_ : (preparedLanguage checker.problem).calls.env = (specification work env ts).env := (Headers.prepared prep).env
  exact scan (env_.symm ▸ syntax_) (fun _ => selected prep) (env_.symm ▸ h.1.written.1)

theorem initial : Within (Ordinary env) checker.problem.store.forest := by
  intro i t src
  have catalog := (Headers.prepared prep).catalog
  change Headers.raw checker.problem.store i = some t at src
  have b := Setup.bound checker.problem.store (by rw [catalog.frame.read]; exact src)
  obtain ⟨a,ref⟩ := (Setup.covered prep h.1.distinct).address b
  have ans : Headers.slot (Headers.index checker.problem) a = some (some t) :=
    (Headers.reference_iff ..).mpr ⟨i,ref,src⟩
  rw [(Headers.prepared prep).rows] at ans
  exact h.1.written.2 a t ans

theorem reports : Within (Ordinary env) (PrivateInputs.discover checker.problem (declarations work)) := by
  have e : checker.problem.env = env := (Headers.prepared prep).env
  rw [←e]
  exact discovery (scanned prep h) (e.symm ▸ initial prep h)

theorem ordinary (load : privateInputs (declarations work) checker.problem = .ok () z) :
    Setup.OrdinaryAnswers env (Setup.Known z) := by
  refine ⟨h.1.written.1,?_⟩
  intro addr ty read
  obtain ⟨i,ref,hit⟩ := Option.bind_eq_some.mp read
  have cat := (Headers.prepared prep).catalog
  rw [(Setup.installation cat load).ref] at ref
  have seen : Discovery.Obtains checker.problem (declarations work) i ty := ⟨z,load,hit⟩
  rcases (cat.frame.obtains (cat.slot_bound ref)).mp seen with src|⟨_,_,err⟩
  · exact initial prep h i ty src
  · exact (reports prep h).report err

end ViveProofs.Inference.Bodies.Checking
