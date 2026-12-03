-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Interpreter

/-! Execute the independent lexical program. Fuel bounds nesting and
    repetition, and an exhausted evaluation has no result. Ordinary
    refusal is a completed result. Every finite source call tree is
    recovered at all sufficiently large budgets, with its exact log. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Program

def Run (p : Program) (name : Option String) (args : List UInt64) (log : List Event) (value : Option UInt64) :=
  ∃ key d, name = some key ∧ p key = some d ∧ args.length = d.body.params.length ∧ d.body.yields args log value ∧
    ∀ e ∈ log, p.Answers (d.resolve e.name) e.args e.answer

theorem Run.answer {p : Program} (h : p.Run name args log value) : p.Answers name args value := by
  obtain ⟨_,_,rfl,found,count,src,calls⟩ := h
  exact .invoke found count src calls

theorem Answers.run {p : Program} (h : p.Answers name args value) : ∃ log, p.Run name args log value := by
  cases h with
  | invoke d len src calls => exact ⟨_,_,_,rfl,d,len,src,calls⟩

private abbrev Call := Option String → List UInt64 → Option Output

private def lookup (r : Call) (d : Definition) : Answerer :=
  fun name args => (r (d.resolve name) args).map Prod.snd

def execute (p : Program) : Nat → Call
  | 0,_,_ => none
  | n+1,name,args => do
    let d ← p (← name)
    if args.length = d.body.params.length then d.body.execute n (lookup (execute p n) d) args else none

private theorem unfold_execute {p : Program} :
    p.execute (n+1) name args = some (log,v) ↔
      ∃ key d, name = some key ∧ p key = some d ∧ args.length = d.body.params.length ∧
        d.body.execute n (lookup (execute p n) d) args = some (log,v) := by
  cases name with
  | none => simp [execute]
  | some key =>
    cases h : p key with
    | none => simp [execute,h]
    | some d => by_cases len : args.length = d.body.params.length <;> simp [execute,h,len]

theorem sound {p : Program} (h : p.execute n name args = some (log,v)) : p.Run name args log v := by
  induction n generalizing name args log v with
  | zero => cases h
  | succ n ih =>
    obtain ⟨key,d,rfl,found,count,ran⟩ := unfold_execute.mp h
    obtain ⟨src,calls⟩ := Procedure.sound ran
    refine ⟨key,d,rfl,found,count,src,?_⟩
    intro e hit
    have seen := calls e hit
    simp only [permits,lookup] at seen
    cases k : p.execute n (d.resolve e.name) e.args with
    | none => simp [k] at seen
    | some pair =>
      rcases pair with ⟨l,w⟩
      simp [k] at seen
      rw [←seen]
      exact (ih k).answer

private def Eventually (q : Nat → Prop) := ∃ n, ∀ k, n ≤ k → q k

private theorem jointly {q : Nat → Event → Prop} (h : ∀ e ∈ log, Eventually (fun k => q k e)) :
    Eventually (fun k => Region.Allowed (q k) log) := by
  induction log with
  | nil => exact ⟨0,by simp [Region.Allowed]⟩
  | cons e es ih =>
    obtain ⟨i,first⟩ := h e (by simp)
    obtain ⟨j,rest⟩ := ih (fun x hx => h x (List.mem_cons_of_mem e hx))
    exact ⟨max i j,fun k hk => List.forall_mem_cons.mpr ⟨first k (by omega),rest k (by omega)⟩⟩

private theorem complete_call {p : Program} (found : p name = some d) (count : args.length = d.body.params.length)
    (src : d.body.yields args log value)
    (ih : ∀ e ∈ log, ∃ tr, Eventually (fun k => p.execute k (d.resolve e.name) e.args = some (tr,e.answer))) :
    Eventually (fun k => p.execute k (some name) args = some (log,value)) := by
  have responses : ∀ e ∈ log, Eventually (fun k => permits (lookup (p.execute k) d) e) := by
    intro ev hit
    obtain ⟨_,n,known⟩ := ih ev hit
    exact ⟨n,fun k hk => by simp [permits,lookup,known k hk]⟩
  obtain ⟨i,subcalls⟩ := jointly responses
  obtain ⟨j,body⟩ := Procedure.enough src
  refine ⟨max i j + 1,?_⟩
  rintro (_|n) large
  · omega
  · exact unfold_execute.mpr ⟨_,_,rfl,found,count,body (by omega) (subcalls n (by omega))⟩

private theorem complete {p : Program} (h : p.Answers name args value) :
    ∃ log, Eventually (fun k => p.execute k name args = some (log,value)) := by
  induction h with
  | invoke d c run _ ih => exact ⟨_,complete_call d c run ih⟩

theorem Run.enough {p : Program} (h : p.Run name args log value) :
    ∃ n, ∀ k, n ≤ k → p.execute k name args = some (log,value) := by
  obtain ⟨_,_,rfl,d,c,run,calls⟩ := h
  exact complete_call d c run fun e he => complete (calls e he)

theorem run_iff {p : Program} : p.Run name args log value ↔ ∃ n, p.execute n name args = some (log,value) := by
  constructor
  · intro h
    obtain ⟨n,ok⟩ := h.enough
    exact ⟨n,ok n (by omega)⟩
  · rintro ⟨n,h⟩; exact sound h

theorem execute_iff {p : Program} :
    p.returns name args value ↔ ∃ fuel log, p.execute fuel (some name) args = some (log,value) := by
  constructor
  · intro h
    obtain ⟨log,src⟩ := h.run
    obtain ⟨n,ok⟩ := run_iff.mp src
    exact ⟨n,log,ok⟩
  · rintro ⟨n,log,h⟩; exact (sound h).answer

theorem Run.unique {p : Program} (a : p.Run key args left x) (b : p.Run key args right y) :
    left = right ∧ x = y := by
  obtain ⟨i,h⟩ := a.enough
  obtain ⟨j,k⟩ := b.enough
  exact Prod.mk.inj (Option.some.inj ((h (max i j) (by omega)).symm.trans (k (max i j) (by omega))))

theorem Answers.unique {p : Program} (a : p.Answers key args x) (b : p.Answers key args y) : x = y := by
  obtain ⟨_,l⟩ := a.run
  obtain ⟨_,r⟩ := b.run
  exact (l.unique r).2

end Program

end Vive.Compiler.Correspondence.Lexical
