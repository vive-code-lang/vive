-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Program
import Vive.Compiler.Correspondence.Lexical.Correctness

/-! A family names the logical declarations covered by a certificate
    and their selected physical workers. Imports in a proof come
    from this family. The program's own name resolution and semantics
    are independent of the selected symbols. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Checked CheckedProc RunPolicy)
open Core.Reference
open Region.Reference

structure Family where
  program : Program
  graph : Checked
  symbol : String → String
  members : List String

def Definition.profile (d : Definition) (symbol : String) : Profile :=
  ⟨symbol,d.body.arity,Borrowed.plain d.body.arity,d.body.result,(fun _ => true),none,.packet⟩

def Family.imports (b : Family) (d : Definition) : Imports where
  lookup := fun name => do
    let key ← d.target name
    if key ∉ b.members then none else
      return (← b.program key).profile (b.symbol key)

structure Member (b : Family) (key : String) where
  defn : Definition
  body : b.program key = some defn
  proc : CheckedProc
  selected : Machine.findProc b.graph (b.symbol key) = .ok proc
  internal : proc.decl.nativeLeaf = none
  valid : Valid defn.body (defn.body.worker proc (b.imports defn))

abbrev Member.profile (m : Member b key) := m.defn.profile (b.symbol key)

def Family.Closed (b : Family) := ∀ key ∈ b.members, Nonempty (Member b key)

theorem Family.Closed.imported {b : Family} (ok : b.Closed) (h : b.imports d name = some sig) :
    ∃ key, d.target name = some key ∧ ∃ member : Member b key, member.profile = sig := by
  cases r : d.target name <;> simp [Family.imports,r] at h
  rename_i key
  obtain ⟨m⟩ := ok key h.1
  refine ⟨key,rfl,m,?_⟩
  simpa [m.body] using h.2

theorem Family.Closed.plain {b : Family} (ok : b.Closed) (h : b.imports d key = some sig)
    (read : sig.params.provide roots key args = some xs) :
    args.length = sig.arity ∧ xs = args.map Borrowed.Actual.word := by
  obtain ⟨_,_,m,rfl⟩ := ok.imported h
  exact Borrowed.provided_plain read

def Offered (imp : Imports) (graph : Checked) (oracle : Provider.Oracle σ) (calls : Contract σ) : Responses σ :=
  fun e x y => ∃ sig, imp e.request = some sig ∧ ∃ slots,
    Invoked graph oracle calls sig.symbol (callArgs e.args sig.result.width) x (.returned e.answer.isSome slots) y ∧
      published sig.arity sig.result e.answer slots

theorem Offered.get {imp : Imports} {event : Event} (h : imp event.request = some sig)
    (offer : Offered imp graph oracle calls event a b) :
    ∃ slots, Invoked graph oracle calls sig.symbol (callArgs event.args sig.result.width) a (.returned event.answer.isSome slots) b ∧
      published sig.arity sig.result event.answer slots := by
  obtain ⟨_,h',answer⟩ := offer
  cases Option.some.inj (h.symm.trans h')
  exact answer

def Family.answers (b : Family) (d : Definition) : Responses σ :=
  fun ev start finish => b.program.Answers (d.target ev.request) ev.args ev.answer ∧ finish = start

theorem Family.answers_trace {b : Family} (ok : Region.Trace (b.answers d) a log z) :
    (∀ e ∈ log, b.program.Answers (d.target e.request) e.args e.answer) ∧ z = a := by
  induction ok with
  | nil => simp
  | cons first _ ih => exact ⟨List.forall_mem_cons.mpr ⟨first.1,ih.1⟩,ih.2.trans first.2⟩

def Member.correct (v : Member b key) (args : List UInt64) (before : World σ) (stop : Machine.Stop) (after_ : World σ) :=
  ∃ value slots, b.program.produces key args value ∧ published v.profile.arity v.profile.result value slots ∧
    stop = .returned value.isSome slots ∧ after_ = before

def Family.correct (b : Family) : Contract σ :=
  fun f m a stop final last => ∀ {key} (v : Member b key) args, args.length = v.profile.arity →
    f = start v.proc args v.profile.result.width → v.correct args (m,a) stop (final,last)

theorem Member.invoked {b : Family} (v : Member b key) (k : entails calls b.correct)
    (arity : args.length = v.profile.arity)
    (ran : Invoked b.graph oracle calls (b.symbol key) (callArgs args v.profile.result.width) before stop after_) :
    v.correct args before stop after_ := by
  cases ran with
  | internal found _ h => cases Except.ok.inj (found.symm.trans v.selected); exact k h v args arity rfl
  | external found native _ => cases Except.ok.inj (found.symm.trans v.selected); simp [v.internal] at native

end Vive.Compiler.Correspondence.Lexical
