-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Setup.Prepared
import ViveProofs.Inference.Bodies.Group.Joint
import ViveProofs.Inference.Persistence.Admission
import ViveProofs.Effects.Link.Graph

/-! The requirements of the ordinary phase can be stated using
    just declaration plans, their source-position answers and
    the syntax of each procedure. -/
namespace ViveProofs.Inference.Bodies.Setup
open Vive.Surface Vive.Surface.Elaboration Unification

theorem Distinct.unique (h : Distinct work) : Headers.UniqueNames work :=
  fun _ a _ b same => Effects.Link.unique_key _ _ h (Array.mem_toList.mpr a) (Array.mem_toList.mpr b) same

def CopyableInput (env : TypeEnv) (answer : Answer) (addr : Headers.Address) :=
  (∀ t, env.isResource t = false) ∨ ∃ t, answer addr t ∧ env.isResource t = false

def Available (s : Headers.Schema) (answer : Answer) (n : Token) :=
  Calls.Named s.language.calls n .unknown ∧ ∃ f, s.plans n.text = some f ∧
    ∀ pos < f.inputs.length, CopyableInput s.env answer (n.text,pos)

structure Profile (s : Headers.Schema) (work : Array Work) (answer : Answer) : Prop where
  distinct : Distinct work
  ordinary : OrdinaryAnswers s.env answer
  headers : ∀ w ∈ work, ∃ ty, Persistence.ReadyWith s.env answer w ty
  bodies : ∀ w ∈ work, ∃ xs, w.function.body = .statements xs ∧ Blocks.Forms (Available s answer) s.env xs

theorem labels {q : Problem} {w : Work} (layout : Headers.layout q.store f = Headers.source env w) :
    Group.labels f.params.toList = Group.names w := by
  have slots := congrArg (fun plan : Headers.Plan => plan.inputs.map (·.1.text)) layout
  simpa [Group.labels,Group.names,Headers.layout,Headers.describe,Headers.source,Headers.sourceParameter,Function.comp_def] using slots

variable {checker : BodyChecker} {work : Array Work} {ts : Headers.Templates}
  {env : TypeEnv} {ext : Std.HashSet String} {z : Problem} {answer : Answer}
variable (prep : prepare work env ext ts = .ok checker) (ins : Installation checker.problem z) (ans : Known z = answer)
include prep ins ans

theorem callable {n : Token} (can : Available (Headers.specification work env ts) answer n) : Callable z n := by
  obtain ⟨target,plan,head,args⟩ := can
  have env_ := environment prep ins
  obtain ⟨sig,found,layout⟩ := row prep ins head
  have size : sig.params.size = plan.inputs.length := by simp [←layout,Headers.layout]
  refine ⟨sig,?_,?_⟩
  · have test := (fresh prep ins).noBinder
    simp only [Calls.Named,Calls.Scope.numeric,scope,env_,templates prep ins,test,found,and_true]
    exact ⟨target.1,target.2.1⟩
  · intro slot mem
    obtain ⟨i,lt,rfl⟩ := Array.getElem_of_mem mem
    have ref := Headers.reference_param found i lt
    rcases args i (size ▸ lt) with all_|⟨t,marked,no⟩
    · exact .inl (env_.symm ▸ all_)
    · have read := marked
      rw [←ans,Known,Headers.readPosition,ref] at read
      exact .inr ⟨t,((represents_model ins.valid).typeOf _ _).mp read,env_.symm ▸ no⟩

theorem active {w : Work} (uniq : Headers.UniqueNames work) (mem : w ∈ work)
    (rule : Persistence.ReadyWith env answer w t) : ∃ sig, Group.Header z w sig t := by
  obtain ⟨sig,found,layout⟩ := Headers.prepared_row prep uniq mem
  have labels := labels layout
  have size : sig.params.size = w.function.params.size := by
    simpa [Group.labels,Group.names] using congrArg List.length labels
  have key : z.signatures[w.decl.name.text]? = some sig := by rw [ins.signatures,found]
  have read (a ty) : Headers.readPosition z a = some ty ↔ answer a ty := by rw [←ans]; rfl
  have ok := (Persistence.available_with read (environment prep ins) key size).mpr rule
  have e := (Persistence.checkContract_iff ..).mp ok
  have got : Persistence.signature z w = sig := by
    simp [Persistence.signature,Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_getD_default,
      Std.HashMap.getD_eq_getD_getElem?,key]
  exact ⟨sig,key,labels,got ▸ e⟩

theorem profile (src : Profile (Headers.specification work env ts) work answer) :
    Group.Profile (Available (Headers.specification work env ts) answer) z work := by
  have start := ready prep ins src.distinct ans src.ordinary
  refine ⟨⟨⟨start,allocated prep ins,fun _ h => callable prep ins ans h⟩,settled prep ins⟩,?_⟩
  intro w mem
  obtain ⟨t,h⟩ := src.headers w mem
  obtain ⟨f,ok⟩ := active prep ins ans src.distinct.unique mem h
  refine ⟨⟨f,t,ok⟩,?_⟩
  rw [environment prep ins]
  exact src.bodies w mem

end ViveProofs.Inference.Bodies.Setup
