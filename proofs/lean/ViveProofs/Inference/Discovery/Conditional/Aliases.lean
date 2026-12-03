-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Paths

/-! A helper can read a projection through an arbitrary chain
    of local aliases, then pass it to a second helper. The
    conditional clause connects the first original receiver to
    the second helper's formal, independently of alias count. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

theorem Term.unary (head : Calls.Named lang.calls t (.procedure f)) (plain : Unambiguous lang t)
    (args : f.params = #[arg]) (value : Term lang vars e (some arg.2.1) none cs) :
    Term lang vars (.call t #[e]) expected (some f.result) (cs ++ [connects f.result expected]) := by
  have valid : Term lang vars (.call t #[e]) expected (some f.result)
      (clauses (pairs #[e] f) (fun _ => cs) ++ [connects f.result expected]) :=
    .procedure plain head (by simp [args]) (by simpa [pairs,args,actual] using value)
  simpa [pairs,args,clauses] using valid

inductive Passed (op : Projection) (callee : Token) : String → List Stmt → Prop where
  | call : Passed op callee x.text [.ret site (some (.call callee #[op.read (.name x)]))]
  | alias (body : Passed op callee t.text rest) : Passed op callee x.text (.bind t none (.name x) :: rest)

theorem Passed.generated (h : Passed op t name body) (head : Calls.Named lang.calls t (.procedure f))
    (single : Unambiguous lang t) (one : f.params = #[arg]) (hit : vars[name]? = some slot) :
    ∃ cs, Body lang out vars body cs ∧ component (op.select lang.calls.env) slot arg.2.1 ∈ cs := by
  induction h generalizing vars with
  | @call site x =>
    have read := Term.project (w := arg.2.1) op (by simp [Ordinary]) (.name (lang := lang) (t := x) hit)
    have call := Term.unary (expected := some out) head single one read
    exact ⟨_,.ret call .nil,by simp⟩
  | @alias xs x y _ ih =>
    obtain ⟨cs,formed,present⟩ := ih (vars := vars.insert x.text slot) (by simp)
    exact ⟨_,.alias (.name hit) formed,List.mem_append_right _ present⟩

theorem source_field {formal : Var} (profile : Profile q ds rules) (valid : Valid q.store) (ok : ExistsModel (ModelSet q ds rules))
    (read : Mentioned ds rules (component (fieldType q.env · name) formal target))
    (arg : Mentioned ds rules (connects caller (some formal))) (seed : (q.store.typeOf caller).1 = some ty)
    (selected : fieldType q.env ty name = some output) (hole : OpenSlot q target) (eligible : Permits q ds target output) :
    Obtains q ds target output := by
  have from_ : Derived q ds rules caller ty := .initial (((represents_model valid).typeOf ..).mp seed)
  exact (from_.send arg |>.project read selected).obtains profile valid ok hole eligible

theorem source_success {formal : Var} (profile : Profile q ds rules) (valid : Valid q.store) (ok : ExistsModel (ModelSet q ds rules))
    (read : Mentioned ds rules (component successType formal target)) (src : Derived q ds rules formal (.result ty err))
    (hole : OpenSlot q target) (eligible : Permits q ds target ty) : Obtains q ds target ty :=
  (Derived.project read src (rfl : successType (.result ty err) = some ty)).obtains profile valid ok hole eligible

end ViveProofs.Inference.Discovery.Conditional
