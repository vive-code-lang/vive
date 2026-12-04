-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Monitor

/-! A checked addition by a positive constant consumes unsigned headroom.
    A checked subtraction consumes magnitude. Guarding a successful
    word result preserves that strict change. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
private theorem unaffected {s : Scope} (ne : k ≠ n) (w : Packet) : (s.assign n w).lookup k = s.lookup k := by
  induction s with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨key,v⟩ := a
    by_cases eq : n = key
    · subst key; simp [Scope.assign,List.lookup,beq_eq_false_iff_ne.mpr ne]
    · simp [Scope.assign,eq,List.lookup,ih]

structure Update (g : Gauge) (n : String) (e : Scalar) where
  strict : Bool
  valid : ∀ {s tr v}, (e.value s).Run tr (some v) → Change strict (g.rank s) (g.rank (s.assign (.named n) v))

def Update.other (ne : g.key ≠ .named n) : Update g n e where
  strict := false
  valid := fun _ => by simp only [Gauge.rank,getWord,unaffected ne]; exact Change.same

def Update.assign (step : Update g n e) (ty : Shape) : Stride g.rank (Computation.action (enter false n ty e)) where
  pace := ⟨step.strict,true⟩
  moves := by
    intro s tr out ran
    rcases (Computation.run_handle ..).mp ran with ⟨_|ws,run,rfl⟩|⟨_,_,rfl⟩
    · exact True.intro
    · obtain ⟨_,value⟩ := unguard run
      exact step.valid value
    · exact True.intro

def towards (key : Binding) (up : Bool) : Gauge :=
  ⟨key,fun x => if up then 2^64-x.toNat else x.toNat⟩

private theorem consumes (up : Bool) {d : UInt64} (positive : d.toNat > 0)
    (ran : operation false (if up then "+" else "-") x d = some y) :
    (towards key up).cost y < (towards key up).cost x := by
  have := x.toNat_lt
  cases up <;> simp [operation,Word.applyWord,Word.arithmetic,Arithmetic.fits,Arithmetic.exactValue] at ran
  all_goals obtain ⟨bound,rfl⟩ := ran; simp [towards]; omega

def Update.exact {g : Gauge} {e : Scalar} (key : g.key = .named n)
    (less : ∀ {s tr v}, (e.value s).Run tr (some v) → ∃ x y, s.lookup g.key = some [x] ∧ v = [y] ∧ g.cost y < g.cost x) :
    Update g n e where
  strict := true
  valid := by
    intro s tr v ok
    obtain ⟨x,y,found,rfl,change⟩ := less ok
    rw [←key]
    simp only [Gauge.rank,getWord,found,known found,Option.bind_some,Packet.one,Option.getD_some]
    exact Change.strict change

def update? (k : Binding) (up : Bool) (name : String) (e : Scalar) : Option (Update (towards k up) name e) :=
  if same : k = .named name then
    match form : stripped e with
    | .binary op a b false =>
      match l : stripped a, r : stripped b with
      | .var n,.lit d =>
        if cmp : n = k ∧ op = (if up then "+" else "-") ∧ 0 < d.toNat then
          some (Update.exact same (fun run => by
            obtain ⟨x,y,hit,ok,rfl⟩ := affine form l r run
            rw [cmp.1] at hit
            rw [cmp.2.1] at ok
            exact ⟨x,y,hit,rfl,consumes up cmp.2.2 ok⟩))
        else none
      | _,_ => none
    | _ => none
  else some (Update.other same)

end Termination

end Vive.Compiler.Correspondence.Lexical
