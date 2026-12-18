-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.QueryProof
import ViveProofs.Packages.Publication
import ViveProofs.Packages.Declarations.Catalog

/-! VC-012. Follow applied calls from published workers into generic
    callees and through the combined bindings of a shared dependency. -/
namespace ViveProofs.Packages.Publication
open Vive.Core Vive.Compiler.Package
open Vive.Analysis.Reachable

/-- A call can fix types in a later worker even if it has open operands of its own. -/
def appliedRoots (members : List Member) : List ProcInstance :=
  members.flatMap fun m =>
    (m.calls.zip (m.callTypes?.getD [])).filterMap fun (n,ts) =>
      if ts.all (· matches .var _) then none else some (ProcInstance.mk n ts)

/-- Resolve a call once. A generic target propagates its type arguments to its callees. -/
def appliedChildren (p : Checked) (call : ProcInstance) : Result (List ProcInstance) := do
  let some target := (p.methods.select call).toOption | return []
  if target.types.isEmpty then return []
  return (← p.proceduresByName[target.name]!.calleesAt target.types).filter (!·.types.isEmpty)

private theorem zipped (sites : List (String × List Ty)) (storage : List String) :
    ((sites.map Prod.fst) ++ storage).zip (sites.map Prod.snd) = sites := by
  induction sites with
  | nil => simp
  | cons s rest ih => cases s; simp [ih]

/-- An issued worker's reachable typed calls seed the selection walk.
    Appended storage hooks do not shift the operands of those calls. -/
theorem Describes.applies (h : Describes p graph deps hidden src q without needs m)
    (worker : m ∈ members) (live : q.callSites = .ok sites) (called : (name,types) ∈ sites)
    (fixed : ¬types.all (· matches Ty.var _)) :
    Reach (appliedRoots members) (appliedChildren p) ⟨name,types⟩ := by
  have typed : sites.any (fun s => !s.2.isEmpty) := List.any_eq_true.mpr
    ⟨(name,types),called,by cases types <;> simp_all⟩
  obtain ⟨_,_,names,_,_,args,_⟩ := h.calls
  refine Reach.root (List.mem_flatMap.mpr ⟨m,worker,?_⟩)
  refine List.mem_filterMap.mpr ⟨(name,types),?_,by simp [fixed]⟩
  rw [names,args]
  simpa [Vive.Compiler.Package.calls,callTypes?,live,Except.toOption,typed,guard,zipped] using called

private theorem rooted {roots : List ProcInstance} (h : Reach roots next call) : ¬roots.isEmpty := by
  induction h with
  | root mem => cases roots <;> simp_all
  | step _ _ _ ih => exact ih

/-- The image records defaults and forwarded choices exactly for reachable
    applications whose type arguments are fully resolved.
    The ordinary method catalog handles conflicts between exact bindings. -/
theorem recorded_iff {prior : Option ProcInstance}
    (capture : closedChoices p members = .ok choices) :
    (call,prior) ∈ choices.getD [] ↔
    Reach (appliedRoots members) (appliedChildren p) call ∧
    call.types.all TypeGrowth.isGround ∧
    p.methods.choice call ProcedureBindings.receiverTarget? =
      prior.elim .original .forward := by
  unfold closedChoices at capture
  dsimp only at capture
  split at capture
  next empty =>
    cases Except.ok.inj capture
    constructor
    · intro none; cases none
    · intro applied; exact (rooted applied.1 empty).elim
  simp only [pure_bind] at capture
  obtain ⟨rows,got,end_⟩ := Result.bind_ok capture
  obtain ⟨order,walk,taken⟩ := collectFromRoots_ok.mp got
  have reached : reachableFromRoots (appliedRoots members) (appliedChildren p) = .ok order := by
    rw [← walk]
    congr 1
    funext req
    dsimp only [appliedChildren,MethodTable.select,Function.comp_apply,MethodIndex.read,MethodTable.direct]
    cases p.methods.choice req ProcedureBindings.receiverTarget? <;> rfl
  have same : choices.getD [] = rows := by
    rw [← Except.ok.inj end_]
    cases rows <;> rfl
  rw [same,taken,List.mem_flatMap]
  constructor
  · rintro ⟨req,visited,emitted⟩
    have path := ((reachableFromRoots_exact reached).2.1 req).mp visited
    dsimp only [Function.comp_apply,MethodIndex.read,MethodTable.direct] at emitted
    by_cases known : req.types.all TypeGrowth.isGround
    · cases chose : p.methods.choice req ProcedureBindings.receiverTarget? <;>
        rw [known,chose] at emitted <;> simp at emitted
      all_goals obtain ⟨rfl,rfl⟩ := emitted; exact ⟨path,known,chose⟩
    · simp [known] at emitted
  · rintro ⟨path,known,choice⟩
    refine ⟨call,((reachableFromRoots_exact reached).2.1 call).mpr path,?_⟩
    dsimp only [Function.comp_apply,MethodIndex.read,MethodTable.direct]
    rw [choice,known]
    cases prior <;> simp

/-- When a supplier retains the producer's choice rows, merging a
    nonempty method table preserves each such selection. -/
theorem ImageRows.preserved {prior : Option ProcInstance}
    (issued : ImageRows s lib image) (inside : supplier ∈ units)
    (included : image.choices?.getD [] ⊆ supplier.choices?.getD [])
    (merged : coalesce units = .ok out) (enabled : ¬out.methods.isEmpty)
    (path : Reach (appliedRoots image.members) (appliedChildren s.checked) call)
    (known : call.types.all TypeGrowth.isGround)
    (choice : s.checked.methods.choice call ProcedureBindings.receiverTarget? =
      prior.elim .original .forward) :
    out.methods.select call = s.checked.methods.select call := by
  have hit := (recorded_iff issued.choices).mpr ⟨path,known,choice⟩
  rw [(Declarations.coalesced merged).applications enabled supplier inside (call,prior) (included hit)]
  simp only [MethodTable.select,choice]
  cases prior <;> rfl

end ViveProofs.Packages.Publication
