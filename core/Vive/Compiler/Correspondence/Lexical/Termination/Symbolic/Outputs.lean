-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Symbolic.Cases
import Vive.Compiler.Correspondence.Lexical.Termination.Operands

/-! Explore successful lexical packets as a finite collection of
    symbolic paths. The family may contain extra cases. Every concrete
    outcome has a path whose conditions hold and whose packet fits. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Symbolic
structure Outputs (env : Environment) (action : Scope → Computation (Option Packet)) where
  cases_ : Cases PacketForm
  covers : ∀ {v s tr xs}, Fits v env s → (action s).Run tr (some xs) → Possible v cases_ (fun p => p.Fits v xs)

abbrev Summary (env : Environment) (e : Scalar) := Outputs env (fun s => e.value s)

namespace Outputs

theorem word {out : Outputs env m} (scope : Fits v env s) (run : (m s).asWord.Run tr (some w)) :
    Possible v (readOne out.cases_) (fun t => Word v t w) := by
  obtain ⟨_,seen⟩ := packet run
  exact (out.covers scope seen).single

def unknown : Outputs env m where
  cases_ := unit .any
  covers := fun _ _ => Possible.unit .any

def lit (w : UInt64) : Summary env (.lit w) where
  cases_ := unit (.atom (.some (.lit w)))
  covers := by
    intro v s tr xs _ ok
    simp only [Scalar.value] at ok
    cases ok
    exact Possible.unit (.cons (Word.term rfl) .nil)

def name (n : Binding) : Summary env (.var n) where
  cases_ := unit (env n)
  covers := by
    intro v s tr xs scope ok
    simp only [Scalar.value] at ok
    exact Possible.unit (scope (result ok))

def refuse : Summary env .refuse where
  cases_ := []
  covers := by intro v s tr xs _ ok; simp only [Scalar.value] at ok; cases ok

def restrict {x : Scalar} (r : Shape) (xs : Summary env x) : Summary env (x.restrict r) where
  cases_ := xs.cases_
  covers := by intro _ _ _ _ h ok; obtain ⟨_,l⟩ := unguard ok; exact xs.covers h l

def project {x : Scalar} (p : Projection) (xs : Summary env x) : Summary env (.project p x) where
  cases_ := follow xs.cases_ (fun a => unit ((a.drop p.offset).take p.shape.width))
  covers := by
    intro v s tr ws scope go
    simp only [Scalar.value] at go
    obtain ⟨x,_,_,run,end_,_⟩ := (Computation.run_thenSome ..).mp go
    cases Option.some.inj (result end_)
    exact (xs.covers scope run).follow (fun _ fit => Possible.unit ((fit.drop _).take _))

def declare {x y : Scalar} (n : Binding) (first : Summary env x) (next : ∀ val, Summary (env.add n val) y) :
    Summary env (.withVar n x y) where
  cases_ := follow first.cases_ (fun a => (next a).cases_)
  covers := by
    intro v s tr ws scope go
    simp only [Scalar.value] at go
    obtain ⟨x,_,_,run,end_,_⟩ := (Computation.run_thenSome ..).mp go
    exact (first.covers scope run).follow fun a fit => (next a).covers (scope.add fit) end_

def recover {x y z : Scalar} (n : Binding) (first : Summary env x)
    (next : ∀ val, Summary (env.add n val) y) (other : Summary env z) : Summary env (.recover n x y z) where
  cases_ := follow first.cases_ (fun a => (next a).cases_) ++ other.cases_
  covers := by
    intro v s tr ws scope go
    simp only [Scalar.value] at go
    obtain ⟨_|x,_,_,run,end_,_⟩ := (Computation.run_bind ..).mp go
    · exact (other.covers scope end_).right
    · exact ((first.covers scope run).follow fun a fit => (next a).covers (scope.add fit) end_).left

def choose {x y z : Scalar} (test : Summary env x) (yes : Summary env y) (no : Summary env z) :
    Summary env (.choose x y z) where
  cases_ := follow (readOne test.cases_) (fun t => assume_ t true yes.cases_ ++ assume_ t false no.cases_)
  covers := by
    intro v s tr ws scope go
    simp only [Scalar.value] at go
    obtain ⟨x,_,_,run,end_,_⟩ := (Computation.run_thenSome ..).mp go
    apply (word (out := test) scope run).follow
    intro t known
    split at end_
    · exact ((yes.covers scope end_).assume_ known (by simp_all)).left
    · exact ((no.covers scope end_).assume_ known (by simp_all)).right

abbrev Group (env : Environment) (args : List Scalar) := Outputs env (fun s => Scalar.operands s args)

def empty : Group env [] where
  cases_ := unit .nil
  covers := by
    intro v s tr ws _ run
    simp only [Scalar.operands] at run
    cases run
    exact Possible.unit .nil

def group (head : Summary env x) (tail : Group env xs) : Group env (x::xs) where
  cases_ := follow head.cases_ fun a => follow tail.cases_ fun b => unit (a.append b)
  covers := by
    intro v s tr ws scope go
    simp only [Scalar.operands] at go
    obtain ⟨_,_,_,lhs,right,_⟩ := (Computation.run_thenSome ..).mp go
    obtain ⟨_,_,_,rhs,end_,_⟩ := (Computation.run_thenSome ..).mp right
    cases Option.some.inj (result end_)
    exact (head.covers scope lhs).follow fun _ a => (tail.covers scope rhs).follow fun _ b => Possible.unit (a.append b)

def tuple (args : Group env xs) : Summary env (.tuple xs) where
  cases_ := args.cases_
  covers := by intro v s tr out scope go; simp only [Scalar.value] at go; exact args.covers scope go

end Outputs

end Symbolic

end Termination

end Vive.Compiler.Correspondence.Lexical
