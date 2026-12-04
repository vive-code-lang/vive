-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Capture
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Binding
import ViveProofs.CoreSyntax.Resolved.Header

/-! A shared byte capture is an operand of the caller. Its
    synthesized name occupies the same position and leaves the
    ordered protocol selector words outside that replacement. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
open Vive.Core (Proc Line Slot)
open Vive.Frontend (parallelInputs)
open Vive.Frontend.Body (parallelCut)

def Physical (p : Proc) := ∀ slot ∈ p.args, ¬Call.grant slot.name

theorem allowed (point : Header.Name s) : ¬Call.grant s := by
  intro eq
  have marked : s.toList.head? = some '@' := beq_iff_eq.mp eq
  have absent := point.excludes (c:='@') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  cases line : s.toList <;> rw [line] at marked absent
  · contradiction
  · exact absent (by simp [Option.some.inj marked])

theorem physical (src : Header.Frame words sig) (typed : CoreSyntax.Resolved.Contract resolve libs loc file name priv sig n d) :
    Physical d := by
  intro slot mem
  have key := List.mem_map_of_mem (f:=fun t : Slot => t.name) mem
  rw [typed.formals.1] at key
  obtain ⟨f,present,eq⟩ := List.mem_map.mp key
  change f.name = slot.name at eq
  rw [←eq]; exact allowed (src.names present)

theorem Copying.width (h : Copying p ln seen n input fresh output) : output.length = input.length := by
  induction h <;> simp_all

theorem Shared.source (h : Shared p seen key i) :
    ∃ hi : i < p.args.length, p.args[i].name = key ∧ p.args[i].ty = .bytes :=
  ⟨h.2.choose,h.2.choose_spec.1⟩

theorem Copying.member {j : Nat} (h : Copying p ln seen n input fresh output) (at_ : fresh[j]? = some slot) :
    ∃ i key, Shared p (input++seen) key i ∧ slot = capture p ln i (n+j) := by
  have extend {i key xs ys} (h : Shared p xs key i) (move : ∀ t ∈ xs, t ∈ ys) : Shared p ys key i := ⟨move _ h.1,h.2⟩
  induction h generalizing j with
  | nil => contradiction
  | place _ _ ih =>
    obtain ⟨i,key,source,eq⟩ := ih at_
    exact ⟨i,key,extend source (by simp [or_left_comm]),eq⟩
  | share one rest ih =>
    cases j with
    | zero =>
      exact ⟨_,_,extend one (fun _ m => List.mem_append_right _ m),(Option.some.inj at_).symm⟩
    | succ j =>
      obtain ⟨i,key,source,eq⟩ := ih (j:=j) at_
      exact ⟨i,key,extend source (by simp [or_left_comm]),by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using eq⟩

private theorem captured (p : Proc) (ln : Line) i n : Call.grant (capture p ln i n).name = false := rfl

theorem Copying.grants (h : Copying p ln seen n input fresh output) (safe : Physical p) :
    Call.grants output = Call.grants input := by
  unfold Call.grants
  induction h with
  | nil => rfl
  | place _ _ ih => rw [List.filter_cons,List.filter_cons,ih]
  | share one _ ih =>
    obtain ⟨idx,name_,_⟩ := one.source
    have good := safe _ (List.getElem_mem idx)
    rw [name_] at good
    simp [captured,good,ih]

theorem Inputs.grants (h : Inputs p ln seen input out words) (safe : Physical p) :
    out.args = p.args ∧ out.body = p.body ∧ Call.grants words = Call.grants input := by
  obtain ⟨slots,plan,rfl⟩ := h
  exact ⟨rfl,rfl,plan.grants safe⟩

theorem cut (partitioned args) : (parallelCut partitioned args).grants = Call.grants args := by
  by_cases written : partitioned = true ∨ args ≠ []
  · rw [explicit written]
  simp at written
  rw [written.2,written.1]
  rfl

def Captures (p : Proc) (ln : Line) (src : Pair) (q : Plan) := q.initial = src ∧
  ∃ mid, Inputs p ln [] src.left.args mid q.left ∧ Inputs mid ln src.left.args src.right.args q.proc q.right

theorem plan_iff : plan p ln w = q ↔ Captures p ln w q := by
  unfold plan Captures
  constructor
  · generalize first : parallelInputs p [] w.left.args ln = a
    obtain ⟨mid,ls⟩ := a
    dsimp only
    generalize second : parallelInputs mid w.left.args w.right.args ln = b
    obtain ⟨last,rs⟩ := b
    intro eq; cases eq
    exact ⟨rfl,mid,inputs_iff.mp first,inputs_iff.mp second⟩
  · rintro ⟨eq,mid,left,right⟩
    rw [inputs_iff.mpr left]
    dsimp only
    rw [inputs_iff.mpr right,←eq]

theorem Captures.body (h : Captures p ln w q) : q.proc.body = p.body := by
  obtain ⟨_,mid,⟨_,_,left⟩,⟨_,_,right⟩⟩ := h
  rw [←right,←left]; rfl

theorem Captures.workers (h : Captures p ln w q) (args : Physical p) (total success) :
    (q.leftCall total).binding.grants = Call.grants w.left.args ∧
    (q.rightCall total success).binding.grants = Call.grants w.right.args := by
  obtain ⟨_,mid,one,two⟩ := h
  obtain ⟨formals,_,left⟩ := one.grants args
  have ok : Physical mid := by unfold Physical; rw [formals]; exact args
  exact ⟨(cut ..).trans left,(cut ..).trans (two.grants ok).2.2⟩

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
