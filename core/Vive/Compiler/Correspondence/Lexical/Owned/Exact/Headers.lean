-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Language
import Vive.Core.Reference.Typing.Arguments

/-! Supply the public ABI of each declaration. The first result position
comes from the lexical parameter widths. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference
open FrameOccupancy.Composition (Inputs)

private def mask (d : Proc) (accept : Slot → Bool) (i : Nat) := (d.args[i]?).any accept

def header (d : Proc) (first : Nat) : Signature :=
  ⟨d.args.length,first,[],mask d Slot.live,fun b => mask d (d.liveOnExit b)⟩

/-- For an authored value definition all parameter lanes are available
on entry. The result lanes are active on ordinary success. Loans of
nominal values return their current grants on both exits. -/
def signature (src : Expression.Source) : Result Signature := do
  let f ← Marked.Body.interface src
  let n ← Marked.Body.arity src.types src.fn.result
  let gs := loanSlots src f
  let first := f.ports.tag
  return {
    width := first + n
    first := first
    grants := gs
    input := fun i => i < first
    output := fun ok i => gs.contains i || (ok && first ≤ i && i < first+n) }

theorem result_layout (fits : signature src = .ok sig) :
    ∃ f n, Marked.Body.interface src = .ok f ∧ Marked.Body.arity src.types src.fn.result = .ok n ∧
      sig.projection = ⟨f.ports.tag,f.ports.tag+n,loanSlots src f⟩ := by
  obtain ⟨_,frame,rest⟩ := Result.bind_ok fits
  obtain ⟨_,width,done⟩ := Result.bind_ok rest
  cases done
  exact ⟨_,_,frame,width,rfl⟩

private def missing : Signature := ⟨0,0,[],fun _ => false,fun _ _ => false⟩

def contracts (source : Owned.Program) (find : String → Option Proc) : Contracts :=
  fun name =>
    match source.source name with
    | some body => (signature body).toOption.getD missing
    | none => (find name).elim missing (fun d => header d 0)

def declared (source : Owned.Program) (find : String → Option Proc) : Program :=
  {toProgram := source,contracts := contracts source find}

def declarations (p : Checked) (name : String) := (p.findProc? name).map (·.decl)

theorem authored (found : source.source name = some c) (fits : signature c = .ok sig) :
    (declared source find).contracts name = sig := by simp [declared,contracts,found,fits,Except.toOption]

def Compatible (sig : Signature) (d : Proc) :=
  sig.width = d.args.length ∧
  ∀ role ∈ d.args.zipIdx, sig.input role.2 = role.1.live ∧ ((sig.first ≤ role.2 ∨ role.2 ∈ sig.grants) →
    sig.output true role.2 = d.liveOnExit true role.1 ∧ sig.output false role.2 = d.liveOnExit false role.1)

instance (sig : Signature) (d : Proc) : Decidable (Compatible sig d) := by unfold Compatible; infer_instance

private theorem vacant (params : Typed.Parameters records decl live s) {i : Nat}
    (found : decl.args[i]? = some slot) (absent : live slot = false) : s[i]! = none := by
  have pres := (params i _ found).present
  rw [absent] at pres
  cases at_ : s[i]! <;> simp [at_] at pres ⊢

theorem Compatible.entryShape (same : Compatible sig decl) (arg : Inputs records decl s) : sig.entry.accepts s := by
  intro i hit no
  have inside : i < decl.args.length := same.1 ▸ (of_decide_eq_true hit).2
  have found := getElem?_pos decl.args i inside
  have live := (same.2 (decl.args[i],i) (List.mem_zipIdx_iff_getElem?.mpr found)).1
  exact vacant (Typed.input_parameters arg) found (live.symm.trans no)

theorem Compatible.exitShape (same : Compatible sig decl) (out : Typed.Parameters records decl (decl.liveOnExit b) s) :
    (sig.exit b).accepts s := by
  intro i hit no
  obtain ⟨shown,bound⟩ := of_decide_eq_true hit
  have inside : i < decl.args.length := same.1 ▸ bound
  have found := getElem?_pos decl.args i inside
  have live := (same.2 (decl.args[i],i) (List.mem_zipIdx_iff_getElem?.mpr found)).2 shown
  exact vacant out found (by cases b <;> first | exact live.1.symm.trans no | exact live.2.symm.trans no)

private def targets (name : String) : Instr → Bool
  | .step (.call n ..) .. => n == name
  | _ => false

/-- Public role masks describe the interpreted declarations and their
    direct suppliers. A supplier's internal helpers stay in its frame. -/
def used (prog : Program) (g : Checked) (name : String) : Bool :=
  (prog.plan name).isSome || g.procs.any fun q =>
    (q.code.toList.any (targets name)) && (prog.plan q.decl.name).isSome

theorem used.local_ (known : prog.plan name = some body) : used prog g name := by
  simp [used,known]

theorem used.callee {g : Checked} {pc : Nat} (decl : g.findProc? name = some q) (known : prog.plan name = some body)
    (fetch : q.code[pc]? = some (.step (.call n ts args ws) yes no)) : used prog g n := by
  rw [Checked.findProc?_eq] at decl
  have key : q.decl.name = name := by simpa using List.find?_some decl
  apply Bool.or_eq_true_iff.mpr (.inr ?_)
  apply List.any_eq_true.mpr
  refine ⟨q,List.mem_of_find?_eq_some decl,Bool.and_eq_true_iff.mpr ⟨?_,by simp [key,known]⟩⟩
  apply List.any_eq_true.mpr
  exact ⟨.step (.call n ts args ws) yes no,List.mem_of_getElem? (by simpa using fetch),by simp [targets]⟩

def Aligned (prog : Program) (p : Checked) :=
  ∀ {q name}, p.findProc? name = some q → used prog p name → Compatible (prog.contracts name) q.decl

theorem Aligned.width (h : Aligned prog p) (lookup : p.findProc? name = some q) (need : used prog p name) :
    (prog.contracts name).width = q.decl.args.length := (h lookup need).1

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
