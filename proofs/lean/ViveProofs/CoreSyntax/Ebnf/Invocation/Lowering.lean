-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Invocation.Derivation
import ViveProofs.CoreSyntax.Layouts.Rules.Calls
import Vive.Frontend.Body

/-! The direct call binder reads the physical cut up to its first
    edge marker. A tail gets two returning continuations. A fork
    uses the same complementary bindings during inference and
    emission, and passes its two labels to the parallel expansion. -/
namespace ViveProofs.CoreSyntax.Ebnf.Invocation
open Vive.Core
open Vive.Frontend.Body
open Vive.Std.Primitives (grantCut?)
open Layouts.Rules (complement Request)
open Header (Name Split splitClause_iff bind_iff)

theorem invoke (r : Ruleset g) (mode : Mode op) (n : Name target) (args : Inputs ws)
    (boundary : ∀ w ∈ ws, Call.Argument w) (edge : Destinations e) :
    Written g (.ref "instruction") (op :: target :: (ws ++ e.words)) ∧
      (Vive.Source.Instruction.text ("call" :: target :: (ws ++ e.words))).call? =
        .ok (some ⟨target,Vive.Source.Call.parse ws,e⟩) :=
  ⟨Form.written r (.invoke mode n args edge),Call.call_iff.mpr ⟨ws,rfl,boundary,Call.parse_iff.mp rfl⟩⟩

def tailSite (source : Line) (target : String) (args : List String) (pc : Nat) : Line :=
  {source with content := source.content.asCall target args ["->",s!"tail success {pc}",s!"tail refusal {pc}"], tailCall := true}

def returned (source : Line) (pc : Nat) (q : Proc) : Proc :=
  {q with
    labels := (s!"tail refusal {pc}",q.body.size+1) :: (s!"tail success {pc}",q.body.size) :: q.labels
    body := q.body ++ #[{source with content := ["return","ok"]},{source with content := ["return","err"]}]}

theorem tail_iff (line : src.words = "tail" :: target :: args) :
    appendStatement resolve records p src = .ok out ↔ ∃ q,
      appendInstruction resolve p (tailSite src target args p.body.size) = .ok q ∧
      out = returned src p.body.size q := by
  simp only [appendStatement,line]
  change (appendInstruction resolve p (tailSite src target args p.body.size) >>= fun q => pure (returned src p.body.size q)) = .ok out ↔ _
  rw [bind_iff]
  simp [eq_comm,pure,Except.pure]

structure Join where
  args : List String
  ok : String
  err : String
  binding : Vive.Source.Call
  cut : Option IR.GrantCut

namespace Join

def Bound (p : Proc) (rest : List String) (j : Join) :=
  Split "->" rest j.args [j.ok,j.err] ∧ Call.Binding (Vive.Source.Call.given j.args) j.binding ∧
    grantCut? p.imports j.binding.grants = .ok j.cut

def workers (j : Join) (p : Proc) (left right : String) :=
  let other := complement (p.args.map (·.name)) j.binding
  [left] ++ j.binding.operands.getD [] ++ ["|",right] ++ other.operands.getD [] ++
    ["->",j.ok,j.err,j.err,j.err,j.err]

def site (j : Join) (src : Line) := {src with grantCut := j.cut,totalFork := true}

theorem inferred (h : Bound p rest j) :
    Request names target actual ("fork" :: left :: right :: "with" :: j.args) ↔
      (target = left ∧ actual = j.binding) ∨ (target = right ∧ actual = complement names j.binding) := by
  simp [Request,←Call.parse_iff,Call.parse_iff.mpr h.2.1]

theorem written (r : Ruleset g) (h : Bound p rest j) (a : Name left) (b : Name right)
    (args : CutRule.Syntax j.args) (y : Name j.ok) (n : Name j.err) :
    Written g (.ref "instruction") ("fork" :: left :: right :: "with" :: rest) := by
  rw [h.1.1]
  exact Form.written r (.fork a b args y n)
end Join

theorem fork_iff (line : src.words = "fork" :: left :: right :: "with" :: rest) :
    appendStatement resolve records p src = .ok q ↔ ∃ j : Join, j.Bound p rest ∧
      appendParallel resolve p (j.site src) (j.workers p left right) = .ok q := by
  simp only [appendStatement,line]
  constructor
  · intro h
    obtain ⟨⟨actuals,exits⟩,split,h⟩ := bind_iff.mp h
    dsimp only at h
    split at h
    · rename_i y n
      obtain ⟨cut,grants,h⟩ := bind_iff.mp h
      exact ⟨⟨actuals,y,n,_,cut⟩,⟨splitClause_iff.mp split,Call.parse_iff.mp rfl,grants⟩,h⟩
    · contradiction
  · rintro ⟨⟨args,y,n,b,cut⟩,⟨source,binding,grants⟩,emit⟩
    dsimp only at source binding grants
    obtain rfl := Call.parse_iff.mpr binding
    refine bind_iff.mpr ⟨_,splitClause_iff.mpr source,?_⟩
    exact bind_iff.mpr ⟨cut,grants,emit⟩

end ViveProofs.CoreSyntax.Ebnf.Invocation
