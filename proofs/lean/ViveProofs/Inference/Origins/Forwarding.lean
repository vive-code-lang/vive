-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Resolution

/-! A synthesized forwarder uses invisible parameter sites and supplied arguments without variable references. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open Vive.Core.Result (bind_ok)
open Resolve (applyForward bindActual forwardArgument forwardedToken)

theorem number : Quiet (.literal s n) := by
  intro bs k t e
  cases e with | operand mem _ => cases mem

theorem flag : Quiet (.boolean s v) := by
  intro bs k t e
  cases e with | operand mem _ => cases mem

private theorem artificial {n : Token} (h : n.toSite.key.1 = 0) : Quiet (.name n) := by
  intro bs k t e
  cases e with
  | name => exact h
  | operand mem _ => cases mem

private theorem invocation {args : Array Expr} (h : ∀ a ∈ args, Quiet a) : Quiet (.call target args) := by
  intro bs k t e
  cases e with | operand mem r => exact h _ (Array.mem_toList.mp mem) bs k t r

private theorem result (h : Quiet e) (edge : Block bs [.ret p (some e)] k t) : k.1 = 0 := by
  cases edge with
  | tail h => cases h
  | head st =>
    cases st with
    | value m expr =>
      simp only [inputs,Option.toList,List.mem_singleton] at m
      cases m
      exact h bs k t expr
    | declaration m | nested m => cases m

def Invisible (ps : Array ParamDecl) := ∀ p ∈ ps, p.name.toSite.key.1 = 0
def Muted (f : FunctionDecl) := ∀ k t, Source (written f) f k t → k.1 = 0

private theorem muted (h : Invisible f.params) (body : f.body = .statements #[.ret s (some e)]) (val : Quiet e) : Muted f := by
  intro k t edge
  cases edge with
  | parameter mem =>
    obtain ⟨p,hit,rfl⟩ := List.mem_map.mp mem
    exact h _ (Array.mem_toList.mp hit)
  | body eq proof =>
    cases FunctionBody.statements.inj (body.symm.trans eq)
    exact result val proof

def Constants (bound : Std.HashMap String Expr) := ∀ (k : String) v, bound[k]? = some v → Quiet v

private theorem add (ok : bindActual s ids before arg = .ok after_) (all : Constants before) (here : Quiet arg.2) :
    Constants after_ := by
  obtain ⟨key,val⟩ := arg
  unfold bindActual at ok
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  intro k x read
  rw [Std.HashMap.getElem?_insert] at read
  split at read
  · cases read;exact here
  · exact all _ _ read

private theorem constants (xs : List (Token × Expr)) (ok : xs.foldlM (bindActual s ids) before = .ok after_)
    (all : Constants before) (args : ∀ a ∈ xs, Quiet a.2) : Constants after_ := by
  induction xs generalizing before with
  | nil => cases ok; exact all
  | cons x xs ih =>
    obtain ⟨_,step,ok⟩ := bind_ok ok
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp args
    exact ih ok (add step all first) more

def GeneratedArgs (args : Array ParamDecl × Array Expr) := Invisible args.1 ∧ ∀ x ∈ args.2, Quiet x

private theorem next (ok : forwardArgument ds a target bound prev p = .ok out)
    (prior : GeneratedArgs prev) (values : Constants bound) : GeneratedArgs out := by
  obtain ⟨ps,args⟩ := prev
  unfold forwardArgument at ok
  dsimp only at ok
  split at ok <;> try contradiction
  cases read : bound[p.name.text]? <;> simp only [read,pure_bind] at ok
  case none =>
    cases ok
    have ord : (forwardedToken a.decl.name args.size p).toSite.key.1 = 0 := by
      simp [forwardedToken,Site.key]
    constructor
    · intro x mem
      rcases Array.mem_push.mp mem with old | rfl
      · exact prior.1 x old
      · exact ord
    · intro x mem
      rcases Array.mem_push.mp mem with old | rfl
      · exact prior.2 x old
      · exact artificial ord
  case some v =>
    repeat' (split at ok <;> try contradiction)
    all_goals
      cases ok
      refine ⟨prior.1,?_⟩
      intro x mem
      rcases Array.mem_push.mp mem with old | rfl
      · exact prior.2 x old
      · exact values _ _ read

private theorem arguments_ (xs : List ParamDecl) (ok : xs.foldlM (forwardArgument ds a target bound) prev = .ok out)
    (prior : GeneratedArgs prev) (all : Constants bound) : GeneratedArgs out := by
  induction xs generalizing prev with
  | nil => cases ok;exact prior
  | cons x xs ih =>
    obtain ⟨_,h,ok⟩ := bind_ok ok
    exact ih ok (next h prior all)

theorem forward (ok : applyForward policy ds a orig target bs callee = .ok f) (args : ∀ x ∈ bs, Quiet x.2) : Muted f := by
  unfold applyForward at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,bound,ok⟩ := bind_ok ok
  obtain ⟨⟨ps,xs⟩,impl,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  rw [←Array.foldlM_toList] at bound impl
  have c := constants _ bound (by simp [Constants]) (by simpa using args)
  have g := arguments_ _ impl (by simp [GeneratedArgs,Invisible]) c
  exact muted g.1 rfl (invocation g.2)

end ViveProofs.Inference.Origins
