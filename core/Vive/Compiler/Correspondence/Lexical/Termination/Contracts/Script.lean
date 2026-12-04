-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Cycle

/-! The declared parameter vector initializes the live packet of a
    labelled lexical worker. A cycle proof with checked callee
    contracts yields its public postcondition and normalization. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
namespace Contracts
structure Script (proc : Procedure) (arity : Nat) where
  first : Scalar
  body : Scalar
  params : ∃ d, proc.params = [("live",d)] ∧ d.width = arity
  entry : proc.body = .labels first #[some body] ∨ proc.body = .labels first #[]
  initial : direct first
  recurrent : direct body

def Script.read (p : Procedure) (n : Nat) : Option (Script p n) :=
  match args : p.params,phase : p.body with
  | [(key,d)],.labels first parts =>
    match h : parts.toList with
    | [] =>
      if ok : key = "live" ∧ d.width = n ∧ direct first then
        some ⟨first,.refuse,⟨d,by rwa [ok.1] at args,ok.2.1⟩,.inr (by
          have one : parts = #[] := by simpa using congrArg List.toArray h
          rwa [one] at phase),ok.2.2,rfl⟩
      else none
    | [some body] =>
      if ok : key = "live" ∧ d.width = n ∧ direct first ∧ direct body then
        some ⟨first,body,⟨d,by rwa [ok.1] at args,ok.2.1⟩,.inl (by
          have one : parts = #[some body] := by simpa using congrArg List.toArray h
          rwa [one] at phase),ok.2.2.1,ok.2.2.2⟩
      else none
    | _ => none
  | _,_ => none

private theorem actuals (h : parameters [("live",d)] ws = some s) : s = Labels.scope ws ∧ ws.length = d.width := by
  by_cases ok : d.contains (ws.take d.width)
  · have size := Shape.size ok
    cases rest : ws.drop d.width <;> simp [parameters,ok,rest] at h
    have eq := List.take_append_drop d.width ws
    rw [rest,List.append_nil] at eq
    rw [eq] at h size
    exact ⟨h.symm,size⟩
  · simp [parameters,ok] at h

def Script.names (s : Script proc n) := calls s.first ++ calls s.body

theorem Script.run {send : Dispatch ι ω} {env : ι} (script : Script proc n) (phases : Cycle n law script.first script.body post)
    (selected : Covered valid script.names) (child : Enters send env valid law) :
    Ends send (Result post ws) (invoke env proc ws) := by
  obtain ⟨ty,h,k⟩ := script.params
  obtain ⟨names,more⟩ := Covered.append.mp selected
  apply Ends.seq (Q := answers (post ws))
  · apply Ends.seq (Ends.done (Q := fun x => x = arguments proc ws) rfl)
    rintro _ rfl
    cases read_ : parameters proc.params ws with
    | none =>
      simp only [arguments,read_]
      exact .done True.intro
    | some scope =>
      obtain ⟨rfl,size⟩ := actuals (h ▸ read_)
      simp only [arguments,read_]
      change Ends send (answers (post ws)) (((control ι).block proc.body).code env (Labels.scope ws))
      rcases script.entry with entry|entry <;> rw [entry]
      · exact phases.body script.initial script.recurrent names more child (size.trans k)
      · exact phases.straight script.initial names child (size.trans k)
  · rintro (_|(_|_|_)) h <;> try contradiction
    exact Ends.done h

theorem Script.valid {p : Borrowed.Program} {d : Borrowed.Definition} (script : Script d.decl.body n)
    (selected : p key = some d) (phase : Cycle n (declares spec) script.first script.body post)
    (child : Covered (Children p d spec) script.names) : Valid p key post := by
  intro d' xs ws roots h args policy chan
  cases Option.some.inj (selected.symm.trans h)
  let q := (p.scheduled policy).on chan
  have sel : q key = some d := selected
  change Ends (dispatch q) _ (start q key xs)
  simp only [start,sel,args]
  exact script.run phase child (enters p d policy chan roots spec)

theorem Script.simple {p : Borrowed.Program} {d : Borrowed.Definition} (script : Script d.decl.body n)
    (selected : p key = some d) (phase : Cycle n (fun _ => True) script.first script.body post)
    (child : Covered (Child p d) script.names) : Valid p key post := by
  intro d' xs ws roots h args policy chan
  cases Option.some.inj (selected.symm.trans h)
  let q := (p.scheduled policy).on chan
  have sel : q key = some d := selected
  change Ends (dispatch q) _ (start q key xs)
  simp only [start,sel,args]
  exact script.run phase child (Termination.enters p d policy chan roots)

end Contracts

end Termination

end Vive.Compiler.Correspondence.Lexical
