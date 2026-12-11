-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Program
import ViveProofs.Surface.Intrinsic

/-! The production specialization queue ends with its actual result
    or a diagnostic. Creating a worker removes one missing pair of a
    declaration and a domain from their finite product. Reusing a
    worker advances the cursor with the same queue. The measure exists
    only in this proof and has no runtime bound or fuel parameter. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Parser (Reads)
open ViveProofs.Effects.Generation (step_iff)
open Pass.Recursion (loop)

private def pool (ts : Table) (env : TypeEnv) : List Key :=
  ts.keys.flatMap fun t => (env.domains.keys ++ ViveProofs.Surface.Intrinsic.integers).map fun n => (t, Ty.named n)

private theorem in_pool {ts : Table} {name : String} (found : ts[name]? = some t) (num : (env.domain a).isSome) :
    (name, a) ∈ pool ts env := by
  have ok : ts[name]?.isSome := by simp [found]
  have key : name ∈ ts.keys := Std.HashMap.mem_keys.mpr (by simpa using ok)
  cases a <;> simp [TypeEnv.domain] at num
  rename_i n
  refine List.mem_flatMap.mpr ⟨name,key,List.mem_map.mpr ⟨n,List.mem_append.mpr ?_,rfl⟩⟩
  cases cell : env.domains[n]? with
  | some d => exact .inl (Std.HashMap.mem_keys.mpr (by simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,cell]))
  | none =>
    cases hit : Vive.Surface.Intrinsic.lookup? n env.declared with
    | none => simp [cell,hit] at num
    | some b =>
      cases b with
      | alias => simp [cell,hit] at num
      | integer _ => exact .inr (ViveProofs.Surface.Intrinsic.representation hit).1

private def unseen (ps : List Key) (ns : Names) := ps.filter fun k => !ns.contains k

private theorem filter_shorter {p : α → Bool} (mem : x ∈ xs) (omit_ : p x = false) :
    (List.filter p xs).length < xs.length := by
  have le := List.length_filter_le p xs
  have ne : (xs.filter p).length ≠ xs.length := by
    intro eq
    rw [List.length_filter_eq_length_iff] at eq
    have := eq _ mem
    simp [omit_] at this
  omega

private theorem fewer {k : Key} {ns : Names} (mem : k ∈ ps) (fresh : ns[k]? = none) (name : String) :
    (unseen ps (ns.insert k name)).length < (unseen ps ns).length := by
  have before : k ∈ unseen ps ns := by simp [unseen, mem, Std.HashMap.contains_eq_isSome_getElem?, fresh]
  have eq : unseen ps (ns.insert k name) = (unseen ps ns).filter (fun t => !(k == t)) := by
    unfold unseen
    rw [List.filter_filter]
    apply List.filter_congr
    intro t _
    simp [Std.HashMap.contains_insert, Bool.not_or]
  rw [eq]
  exact filter_shorter before (by simp)

private def measure (ts : Table) (s : Instances) (q : Problem) :=
  ((unseen (pool ts q.env) s.names).length, q.templateCalls.size - s.cursor)

private theorem decreases (h : Issued ts r a s q next z) (num : Argument q r a)
    (env : z.env = q.env) (bound : s.cursor < q.templateCalls.size) :
    Prod.Lex (· < ·) (· < ·) (measure ts next z) (measure ts s q) := by
  cases h with
  | reused _ _ same =>
    simp only [measure, Instances.record, env, same]
    exact .right _ (by omega)
  | made miss t val row _ _ _ _ _ =>
    have less := fewer (in_pool val num.1) miss (freshName s (key r a))
    simp only [measure, Instances.record, created, env]
    exact .left _ _ less

abbrev Outcome := EStateM.Result String Problem Instances

/-- A finite sequence of actual step evaluations returning the indicated
    result. The final step either stops or actually raises the diagnostic. -/
inductive Finite (units : Array Input) (ts : Table) : Instances → Problem → Outcome → Prop where
  | failed (error : Instances.step units ts s q = .error msg z) : Finite units ts s q (.error msg z)
  | done (stop : Reads (Instances.step units ts s) q (.done last) z) : Finite units ts s q (.ok last z)
  | advance (yield : Reads (Instances.step units ts s) q (.yield next) z)
      (rest : Finite units ts next z out) : Finite units ts s q out

theorem Finite.result (h : Finite units ts s q out) : loop (Instances.step units ts) s q = out := by
  induction h with
  | failed err => rw [loop]; simp [Bind.bind, EStateM.bind, err]
  | done stop => unfold Reads at stop; rw [loop]; simp [Bind.bind, EStateM.bind, stop]; rfl
  | advance step _ ih => unfold Reads at step; rw [loop]; simp [Bind.bind, EStateM.bind, step, ih]

private theorem terminates (s : Instances) (q : Problem) (plans : Elaboration.Templates.collect units q.env pub = .ok ts)
    (ready : Usable q) : ∃ out, Finite units ts s q out := by
  cases test : Instances.step units ts s q with
  | error msg z => exact ⟨_,.failed test⟩
  | ok result z =>
    cases result with
    | done last => exact ⟨_,.done test⟩
    | yield next =>
      obtain ⟨b, step⟩ := (step_iff ..).mp test
      obtain ⟨usable, a, numeric, act⟩ := resolve_issued plans ready (Array.getElem_mem b) step
      have env := (Persistence.resolve step).across.env
      have lt := decreases act numeric env b
      obtain ⟨out, more⟩ := terminates next z (env.symm ▸ plans) usable
      exact ⟨out, .advance test more⟩
termination_by measure ts s q
decreasing_by exact lt

theorem finite (s : Instances) (q : Problem) (plans : Elaboration.Templates.collect units q.env pub = .ok ts)
    (ready : Usable q) : Finite units ts s q (loop (Instances.step units ts) s q) := by
  obtain ⟨out, proof⟩ := terminates s q plans ready
  rw [proof.result]
  exact proof

/-- Whenever the compiler reaches its instance queue, a finite trace
    determines the outcome. This includes recursive schemes, nested
    requests and a diagnostic in a newly specialized body. -/
theorem checkPrepared_finite {ws : Array Work} (plans : Elaboration.Templates.collect units env pub = .ok ts)
    (prep : prepare ws env ext ts = .ok checker)
    (input : Reads (privateInputs (ws.map (·.decl))) checker.problem () u)
    (body : Reads (ws.mapM infer) u rows v) (solved : Reads solveConstraints v () q) :
    Finite units ts {rows} q (loop (Instances.step units ts) {rows} q) := by
  obtain ⟨ready, same, _⟩ := before_queue (usable_checker prep) input body solved
  have actual : q.env = env := same.trans (Headers.prepared prep).env
  exact finite {rows} q (actual.symm ▸ plans) ready

end ViveProofs.Inference.Templates
