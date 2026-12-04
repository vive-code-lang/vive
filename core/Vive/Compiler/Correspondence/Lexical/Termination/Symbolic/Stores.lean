-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Symbolic.Explore
import Vive.Compiler.Correspondence.Lexical.Termination.Closure
import Vive.Compiler.Correspondence.Lexical.Termination.Cursor

/-! A symbolic environment tracks the formulas of named values at
    continuing exits. Leaving a declaration forgets its inner binding.
    The scope invariant keeps the positions of all surrounding names. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Symbolic
def active (again : Bool) (s : Scope) : Flow := if again then .inr (.again s) else .inl s

theorem continues {r : Action} (h : Continues r x log y) : ∃ b, r x log (active b y) :=
  h.elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)

theorem shape {r : Action} (stable_ : Stable r) (step : r x log (active b y)) : frame y = frame x := by
  have same := stable_ (fun s => s = frame x) rfl step
  cases b <;> exact same

private theorem presence (s : Scope) (k : Binding) : ((frame s).lookup k).isSome = (s.lookup k).isSome := by
  induction s with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨m,v⟩ := p
    cases h : k == m <;> simp [List.lookup,h,ih]

theorem kept {b : Block} (step : b.run x log (active again y)) (h : x.lookup k = some ws) : ∃ vs, y.lookup k = some vs := by
  have key : (y.lookup k).isSome := by rw [←presence,shape (stable b) step,presence,h]; rfl
  exact Option.isSome_iff_exists.mp key

private theorem assigned {s : Scope} (h : (s.assign n val).lookup k = some xs) :
    k = n ∧ xs = val ∨ k ≠ n ∧ s.lookup k = some xs := by
  induction s with
  | nil => cases h
  | cons p rest ih =>
    obtain ⟨m,u⟩ := p
    by_cases eq : n = m
    all_goals by_cases same : k = m
    · simp_all [Scope.assign,List.lookup]
    · simp_all [Scope.assign,List.lookup,beq_eq_false_iff_ne.mpr same]
    · simp [Scope.assign,List.lookup,same,eq] at h
      exact .inr ⟨by rw [same]; exact Ne.symm eq,by simp [List.lookup,same,h]⟩
    · simp only [Scope.assign,eq,if_false,List.lookup,beq_eq_false_iff_ne.mpr same] at h ⊢
      exact ih h

theorem Fits.assign (env : Fits v e s) (p : PacketForm.Fits v pat ws) : Fits v (e.add n pat) (s.assign n ws) := by
  intro k xs hit
  rcases assigned hit with ⟨rfl,rfl⟩|⟨ne,got⟩
  · simpa [Environment.add] using p
  · simpa [Environment.add,ne] using env got

theorem Fits.forget (s : Fits v env out) (h : frame out = frame ((k,init)::outer)) : Fits v (env.add k .any) out.tail := by
  cases out with
  | nil => simp [frame] at h
  | cons q xs =>
    obtain ⟨n,w⟩ := q
    simp only [frame_add,List.cons.injEq,Prod.mk.injEq] at h
    obtain ⟨⟨rfl,_⟩,_⟩ := h
    intro key ws found
    by_cases hit : key = n
    · simp only [Environment.add,hit,if_true]; exact .any
    · simp only [Environment.add,hit,if_false]
      exact s (by simpa only [List.lookup,beq_eq_false_iff_ne.mpr hit,List.tail_cons] using found)

abbrev Branch := Bool × Environment

structure Transfers (env : Environment) (action : Action) where
  final : List Branch
  covers : ∀ {v s log b out}, Fits v env s → action s log (active b out) → ∃ f, (b,f) ∈ final ∧ Fits v f out

namespace Transfers

def any : Transfers env r where
  final := [(true,fun _ => .any),(false,fun _ => .any)]
  covers := by intro _ _ _ b _ _ _; exact ⟨fun _ => .any,by cases b <;> simp,@Fits.empty _ _⟩

def done : Transfers env Block.done.run where
  final := [(false,env)]
  covers := by
    rintro _ _ _ b _ h ⟨_,eq⟩
    cases b <;> cases eq
    exact ⟨env,by simp,@h⟩

def after (a : Transfers env body) (b : ∀ f, Transfers f tail) : Transfers env (Lexical.after body tail) where
  final := a.final.flatMap fun (again,e) => if again then [(true,e)] else (b e).final
  covers := by
    rintro v s l again out env ⟨x,_,_,lhs,rhs,_⟩
    cases x with
    | inl y =>
      obtain ⟨f,hit,h⟩ := a.covers (b := false) env lhs
      obtain ⟨g,sel,ok⟩ := (b f).covers h rhs
      exact ⟨g,List.mem_flatMap.mpr ⟨_,hit,sel⟩,@ok⟩
    | inr x =>
      obtain ⟨_,eq⟩ := rhs
      cases again <;> cases eq
      obtain ⟨f,hit,h⟩ := a.covers (b := true) env lhs
      exact ⟨f,List.mem_flatMap.mpr ⟨_,hit,by simp⟩,@h⟩

def assign (e : Summary env x) (n : String) (d : Shape) : Transfers env (Computation.action (enter false n d x)) where
  final := e.cases_.map fun (_,p) => (false,env.add (.named n) p)
  covers := by
    intro v s tr b out scope go
    rcases (Computation.run_handle ..).mp go with ⟨_|ws,run,eq⟩|⟨_,_,eq⟩ <;> cases b <;> cases eq
    obtain ⟨_,ans⟩ := unguard run
    obtain ⟨cs,p,hit,_,fit⟩ := e.covers scope ans
    exact ⟨_,List.mem_map.mpr ⟨_,hit,rfl⟩,Fits.assign scope fit⟩

def select {test : Scalar} (yes : Transfers env y) (no : Transfers env n) : Transfers env (Lexical.select test y n) where
  final := yes.final ++ no.final
  covers := by
    rintro v s tr b out scope ⟨choice,_,_,expr,go,_⟩
    rcases (Computation.run_handle ..).mp expr with ⟨_|w,_,rfl⟩|⟨_,_,rfl⟩
    · obtain ⟨_,eq⟩ := go; cases b <;> cases eq
    · simp only [decideBranch] at go
      split at go
      · obtain ⟨f,hit,h⟩ := yes.covers scope go
        exact ⟨f,List.mem_append_left _ hit,@h⟩
      · obtain ⟨f,hit,h⟩ := no.covers scope go
        exact ⟨f,List.mem_append_right _ hit,@h⟩
    · obtain ⟨_,eq⟩ := go; cases b <;> cases eq

private theorem pop {z : Flow} (eq : active again out = z.pop) : ∃ s, z = active again s ∧ out = s.tail := by
  cases again <;> rcases z with _|(_|_|_) <;> cases eq <;> exact ⟨_,rfl,rfl⟩

def declare {body : Block} (e : Summary env expr) (r : ∀ p, Transfers (env.add (.named n.text) p) body.run) :
    Transfers env (Block.declare n d expr body).run where
  final := e.cases_.flatMap fun (_,v) => (r v).final.map fun (again,env) => (again,env.add (.named n.text) .any)
  covers := by
    rintro v s tr b out scope ⟨mid,_,_,expr,go,_⟩
    rcases (Computation.run_handle ..).mp expr with ⟨_|ws,run,rfl⟩|⟨_,_,rfl⟩
    · obtain ⟨_,eq⟩ := go; cases b <;> cases eq
    · obtain ⟨_,ans⟩ := unguard run
      obtain ⟨cs,p,hit,_,fit⟩ := e.covers scope ans
      obtain ⟨z,_,_,body_,⟨_,eq⟩,_⟩ := go
      obtain ⟨vars,rfl,rfl⟩ := pop eq
      obtain ⟨f,sel,h⟩ := (r p).covers (Fits.add scope fit) body_
      exact ⟨_,List.mem_flatMap.mpr ⟨_,hit,List.mem_map.mpr ⟨_,sel,rfl⟩⟩,Fits.forget h (shape (stable body) body_)⟩
    · obtain ⟨_,eq⟩ := go; cases b <;> cases eq

end Transfers

def followBody (env : Environment) : (body : Block) → Transfers env body.run
  | .done => .done
  | .declare n _ e b => .declare (explore env e) (fun x => followBody (env.add (.named n.text) x) b)
  | .assign n ty e b => (Transfers.assign (explore env e) n.text ty).after (fun st => followBody st b)
  | .branch _ _ y n b => ((followBody env y).select (followBody env n)).after (fun st => followBody st b)
  | _ => .any

end Symbolic

end Termination

end Vive.Compiler.Correspondence.Lexical
