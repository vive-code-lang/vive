-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Implements
import Vive.Compiler.Correspondence.Lexical.Transitions
import Vive.Compiler.Correspondence.Lexical.SelectArm

/-! Validate a scrutinee, its selected clause, and the transfer of its
    projected fields into lexical homes. Leaving the clause removes
    those homes on each control edge. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)

private def Destination.under (d : Destination) (n : Nat) := {d with removed := n+d.removed}

@[simp] private theorem Destination.accept_under (d : Destination) (n : Nat) (s : Scope) :
    (d.under n).accept s = d.accept (s.drop n) := by
  unfold accept; simp [under,Nat.add_comm]

def Edges.under (edges : Edges) (n : Nat) :=
  Edges.mk (edges.next.under n) (edges.leave.under n) (edges.again.under n)

theorem Edges.exit (e : Edges) (n : Nat) (v : Flow) :
    (e.under n).resolve v = e.resolve (Flow.remove n v) := by
  rcases v with xs|(xs|xs|w) <;> simp [under,resolve,escape,Flow.remove]

def Arms.enter (arms : Arms) (dest : Fin arms.size → Destination) (e : Edges) : arms.Choice → Endpoint :=
  Sum.elim (fun x => (dest x.1).accept x.2) e.escape

@[simp] private theorem Arm.seen (a : Arm) (ws : Terms) (vars : Scope Terms) (v : Inputs) :
    (a.scope ws vars).eval v = a.scope (ws.eval v) (vars.eval v) := a.maps ws vars (Term.eval v)

def Arms.branch (arms : Arms) (subject : Scalar) (out : Edges) (enter : Fin arms.size → Destination) :
    Reify (arms.subject subject) (arms.enter enter out) :=
  Reify.value subject (f := arms.route) (fun _ => rfl) fun vars f w => do
    match w with
    | none => return ⟨.answer none,fun _ _ => rfl⟩
    | some ws =>
      let some ⟨i,ok⟩ := arms.select? f ws | throw "source arm is undetermined"
      match i with
      | none => return ⟨.answer none,fun v hv => by
          simp [route,optional,ok v hv,Arms.enter,Edges.escape,Endpoint.eval]⟩
      | some i => return ⟨(enter i).accept (arms[i].scope ws vars),fun v hv => by
          simp [route,optional,ok v hv,Arms.enter]⟩

theorem Implements.indexed {start : ι → Scope → Endpoint} {body : ι → Region Event Scope α}
    {plans : ∀ i, Script (body i)} (work : ∀ i, Implements w (start i) (plans i) out k) :
    Implements w (fun (a : ι × Scope) => start a.1 a.2) (syntaxPlan.indexed plans) out k := by
  intro σ p policy oracle calls meaning roots probe ok
  have one := fun i => work i σ p policy oracle calls meaning roots ok
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨⟨i,s⟩,world⟩ _ _ _ h source
    exact (one i).tracks.forward (a := (s,world)) h source
  · rintro ⟨⟨i,s⟩,world⟩ _ _ _ _ h run final
    exact (one i).tracks.backward (a := (s,world)) h run final
  · rintro ctx ⟨i,s⟩ _ _ ready
    exact (one i).safe ctx ready
  · rintro ctx ⟨i,s⟩ _ _ ready
    exact (one i).visible ctx ready

theorem Implements.inspect {arms : Arms} {work : Fin arms.size → Action} {plan : ∀ i, Script (work i)} {dest : Fin arms.size → Destination} {e : Edges}
    (first : Implements w pre (.compute (arms.subject subject)) (arms.enter dest e))
    (body : ∀ i, Implements w (dest i).accept (plan i) (e.under arms[i].names.length).resolve) :
    Implements w pre (syntaxPlan.inspect arms subject plan) e.resolve := by
  have handlers (i : Fin arms.size) : Implements w (dest i).accept ((plan i).seq (.pure (Flow.remove arms[i].names.length))) e.resolve :=
    (body i).seq (pure (e.exit _))
  exact first.seq ((indexed handlers).cases (pure (fun _ => rfl)))

def tabulate {α : Fin n → Type} (get : (i : Fin n) → Result (α i)) : Result ((i : Fin n) → α i) :=
  match n with
  | 0 => .ok (fun i => Fin.elim0 i)
  | _+1 => do
    let first ← get 0
    let rest ← tabulate fun i => get i.succ
    return Fin.cases first rest

end Vive.Compiler.Correspondence.Lexical
