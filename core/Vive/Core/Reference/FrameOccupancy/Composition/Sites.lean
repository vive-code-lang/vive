-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Rules
import Vive.Certification
import Vive.Certification.Traversal

/-! Check ordinary transitions and validate flow rows under a profile-specific rule. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check

private def returns (proc : CheckedProc) (ok : Bool) :=
  proc.decl.nativeLeaf.isSome || proc.code.any fun | .ret b => b == ok | _ => false

private theorem can_return (hit : .ret ok ∈ proc.code ∨ proc.decl.nativeLeaf.isSome) : returns proc ok = true := by
  apply Bool.or_eq_true_iff.mpr
  rcases hit with returned | foreign
  · exact .inr (Array.any_eq_true'.mpr ⟨_,returned,by simp⟩)
  · exact .inl foreign

/-- Capture the thunks as arguments. Lean otherwise recomputes the exit rows
    for each window and pair of repeated arguments. -/
private def exitRow (yes no : Thunk Facts) (ok : Bool) := (if ok then yes else no).get

/-- Check earlier occurrences of a repeated argument in both returned frames. -/
private def repeats (accept : Nat × Nat → Bool) (xs : List (Nat × Nat)) :=
  xs.foldr (fun p (s : Std.HashSet Nat × Bool) =>
    let hit := s.1.containsThenInsert p.1
    (hit.2, s.2 && (!hit.1 || accept p))) ({},true)

private theorem repeats_eq (accept : Nat × Nat → Bool) (xs : List (Nat × Nat)) :
    (∀ i, (repeats accept xs).1.contains i ↔ i ∈ xs.map Prod.fst) ∧
    ((repeats accept xs).2 ↔ xs.Pairwise fun p q => p.1 ≠ q.1 ∨ accept p) := by
  simp only [repeats,Std.HashSet.containsThenInsert_snd,Std.HashSet.containsThenInsert_fst]
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.foldr_cons,List.pairwise_cons]
    constructor
    · intro i
      simp only [Std.HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq,List.map_cons,List.mem_cons,ih.1]
      rw [eq_comm (a := p.1)]
    · simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ih.1,ih.2]
      rw [and_comm]
      by_cases valid : accept p
      · simp [valid]
      · simp only [ih.1,valid,Bool.false_eq_true,List.mem_map,not_exists,not_and,or_false,ne_eq,eq_comm (a := p.1)]

private instance checkAliases (rs : List Record) (out : Bool → Facts) (row : Facts) (ids : List Nat) :
    Decidable (Aliases rs out row ids) :=
  let valid := fun p : Nat × Nat => Ownership.disposable rs row[p.1]! ∧ ∀ ok : Bool, Ownership.disposable rs (out ok)[p.2]!
  decidable_of_iff (repeats (fun p => decide (valid p)) ids.zipIdx).2
    (by simpa [Aliases,valid] using (repeats_eq (fun p => decide (valid p)) ids.zipIdx).2)

private def checkStep (program : Checked) (names : List String) (d : Proc) (a yes no : Facts)
    (op : Op) : Result (PLift (Step program names d a yes no op)) := do
  match op with
  | .call name _ xs ws =>
    if member : name ∈ names then
      match found : program.findProc? name with
      | none => throw s!"unknown callee '{name}'"
      | some callee =>
        let inputs := gatherArgs a xs
        if fits : Fits program.records callee.decl inputs then
          if preflight : ws.isEmpty = false → Refines a no then
            let output := outputs program.records callee.decl
            let out := exitRow (Thunk.mk fun _ => output true) (Thunk.mk fun _ => output false)
            if windows : Windowed out ws inputs then
              if restored : ∀ ok : Bool, returns callee ok = true →
                  Refines (resume a xs (out ok)) (if ok then yes else no) then
                if aliases : Aliases program.records out a xs then
                  return ⟨by
                    have same : out = output := by funext ok; cases ok <;> rfl
                    rw [same] at windows restored aliases
                    exact .call member found fits preflight windows aliases (fun ok hit => restored ok (can_return hit))⟩
                throw "repeated argument may carry an owner"
              throw s!"return from '{name}' does not establish the caller's frame"
            throw s!"window passed to '{name}' lacks a retained descriptor"
          throw s!"window refusal before '{name}' does not establish the caller's frame"
        throw s!"arguments to '{name}' have unproved occupancy, byte descriptor or product shape"
    throw s!"callee '{name}' is outside the inspected graph"
  | other =>
    match computed : primitive program.records d a other with
    | none => throw "unsupported primitive"
    | some edges =>
      if good : Refines edges.yes yes then
        if bad : ∀ b ∈ edges.no, Refines b no then return ⟨.op computed good bad⟩
        throw "refusal does not establish the successor frame"
      throw "success does not establish the successor frame"

def checkAt (program : Checked) (names : List String) (d : Proc)
    (facts : Nat → Facts) (pc : Nat) (instr : Instr) :
    Result (PLift (At program names d facts pc instr)) := do
  match instr with
  | .step op yes no => checkStep program names d (facts pc) (facts yes) (facts no) op
  | .ret ok =>
    if valid : Refines (facts pc) (outputs program.records d ok) then return ⟨valid⟩
    throw "return does not establish the declared occupancy or reference origin"
  | .jump dst =>
    if valid : Refines (facts pc) (facts dst) then return ⟨valid⟩
    throw "jump does not establish the successor frame"
  | .fault => return ⟨True.intro⟩

/-- Reuse the two whole-graph analyses for every procedure in a certificate. -/
structure FlowPlan (p : Checked) where
  total : Std.HashSet String
  calls : CallFrame.Plan
  total_eq : total = p.withoutErr
  calls_eq : calls = CallFrame.infer p

def FlowPlan.infer (p : Checked) : FlowPlan p := ⟨p.withoutErr,CallFrame.infer p,rfl,rfl⟩

def FlowPlan.inspect (plan : FlowPlan p) (src : Program) (q : CheckedProc) (entryGap : String)
    {rule : SiteRule} (check : ∀ facts pc instr, Result (PLift (rule facts pc instr))) :
    Certification.Result (PLift (∃ rows, CertifiedRows src p q rows rule)) := do
  let fail := Certification.Failure.mk q.decl.name
  match declared : Check.checkSlotDeclarations src q.decl with
  | .error e => throw (fail none e)
  | .ok () =>
  match flow : Check.flowStates src q.decl q.code plan.total plan.calls with
  | .error e => throw (fail none e)
  | .ok rows =>
  let slots := q.decl.slots.toArray
  match init : slots.mapM (Check.entrySlot q.decl) with
  | .error e => throw (fail none e)
  | .ok first =>
  let ⟨facts,agree⟩ := snapshot p.records q.decl rows (.ofArray q.decl slots rfl)
  if start : Refines (initial p.records q.decl first) (facts 0) then
    let sites ← Certification.indices
      (P := fun i : Fin q.code.size => (state rows i).size = (state rows 0).size → rule facts i q.code[i])
      fun i => do
        if live : (state rows i).size = (state rows 0).size then
          let point ← (check facts i q.code[i]).mapError (fail (some i))
          return ⟨fun _ => point.down⟩
        else return ⟨fun same => (live same).elim⟩
    return ⟨⟨rows,plan.calls_eq ▸ plan.total_eq ▸ flow,declared,⟨first,init,agree ▸ start⟩,by
      intro pc instr hit
      obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
      rw [← agree]
      exact sites.down ⟨pc,inside⟩⟩⟩
  throw (fail none entryGap)

end Vive.Core.Reference.FrameOccupancy.Composition
