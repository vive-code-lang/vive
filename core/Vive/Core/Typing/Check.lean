-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification
import Vive.Core.Typing.Rules

/-! A terminating decision procedure for explicit annotations. It checks
    finite tables. It never expands a call, iterates a loop, or assumes a
    bound on the number of times an instruction can execute. -/
namespace Vive.Core.Typing

attribute [local instance] decideDistinct decideImplication

export Certification (Failure)

private abbrev Verdict := Except Failure Unit

@[inline] private def require (why : Failure) (claim : Prop) [Decidable claim] : Verdict :=
  if claim then .ok () else .error why

@[simp] private theorem require_iff [Decidable claim] : require why claim = .ok () ↔ claim := by
  unfold require; split <;> simp_all

@[simp] private theorem sequence_iff (a b : Verdict) :
    (a >>= fun _ => b) = .ok () ↔ a = .ok () ∧ b = .ok () := by
  cases a <;> simp [bind,Except.bind]

@[specialize] private def each (test : α → Verdict) : List α → Verdict
  | [] => .ok ()
  | a :: rest => do test a; each test rest

@[simp] private theorem each_iff (test : α → Verdict) (xs : List α) :
    each test xs = .ok () ↔ ∀ x ∈ xs, test x = .ok () := by
  induction xs <;> simp_all [each]

def preflight : Op → Bool
  | .call _ _ _ ws => !ws.isEmpty
  | _ => false

theorem preflight_edge (refusal : preflight op = true) :
    Next g pc s (.step op a b) b s := by
  unfold preflight at refusal
  split at refusal
  · exact .preflight (by simpa using refusal)
  · contradiction

private structure SlotFacts (g : Env) where
  unowned : AbsentType g Ty.owns
  shared : AbsentType g Ty.isExclusiveView
  plain : Decidable (!g.slots.any (·.placeHome.isSome))
  addresses : Thunk (Addresses g)

@[inline] private def decideReads (facts : SlotFacts g) : Decidable (Reads g f op) := by
  letI : Decidable (ExclusiveReads g f op) :=
    if yes : facts.shared.val then .isTrue (.inr (by simp [facts.shared.property yes])) else inferInstance
  letI := facts.plain
  letI : Decidable (SeparatePlaces g f op) := decidePlaces (fun _ => facts.addresses.get)
  unfold Reads Separates
  infer_instance

private def checkInstruction (g : Env) (facts : SlotFacts g) (notes : Notes) (size pc : Nat) (s : Point) (ins : Instr) : Verdict :=
  let fault := Certification.Failure.mk g.caller.name (some pc)
  let fits := fun k t => k < size ∧ Flows g notes k t
  match ins with
  | .fault => .ok ()
  | .ret ok => require (fault "return occupancy or declared origin") (Returns g s.frame ok)
  | .jump k => require (fault "jump disagrees with target context") (fits k s)
  | .step op a b => do
    -- Inline the type and occupancy decisions to share the traversal of the operands.
    @require (fault "operand type, projection, or call frame") (HasOperands g op) (inline inferInstance)
    require (fault "returned window has no surviving lender") (Retirable g s.frame op)
    @require (fault "operand occupancy or conflicting loan") (Reads g (retire g s.frame op) op) (decideReads facts)
    require (fault "success disagrees with target context") (fits a (advance g s op true))
    require (fault "refusal disagrees with target context") (refuses g pc s op → fits b (advance g s op false))
    require (fault "window preflight disagrees with target context") (preflight op → fits b s)

private theorem checkInstruction_iff :
    checkInstruction g facts notes size pc s ins = .ok () ↔ Local g s ins ∧
      ∀ k t, Next g pc s ins k t → k < size ∧ Flows g notes k t := by
  cases ins <;> simp only [checkInstruction, sequence_iff, require_iff]
  case fault =>
    exact ⟨fun _ => ⟨.fault,fun _ _ h => by cases h⟩,fun _ => trivial⟩
  case ret ok =>
    exact ⟨fun ok => ⟨.ret ok,fun _ _ h => by cases h⟩,fun ⟨h,_⟩ => by cases h; assumption⟩
  case jump k =>
    exact ⟨fun ok => ⟨.jump,fun _ _ h => by cases h; exact ok⟩,fun ⟨_,rule⟩ => rule _ _ .jump⟩
  case step op a b =>
    constructor
    · rintro ⟨types,valid,reads,yes,no,before⟩
      refine ⟨.step types reads valid,?_⟩
      intro k t edge
      cases edge with
      | success => exact yes
      | refusal can => exact no can
      | preflight nonempty => exact before (by simp [preflight,nonempty])
    · rintro ⟨ok,edges⟩
      cases ok with
      | step types reads valid =>
        exact ⟨types,valid,reads,edges _ _ .success,fun h => edges _ _ (.refusal h),
          fun h => edges _ _ (preflight_edge h)⟩

private def checkSite (g : Env) (facts : SlotFacts g) (notes : Notes) (q : CheckedProc) (pc : Nat) : Verdict :=
  match notes.point q.decl.name pc with
  | none => .ok ()
  | some s => do
    letI : Decidable (Recorded g q pc s) := decideRecorded facts.unowned
    require ⟨q.decl.name,some pc,"context disagrees with admission or unwind mask"⟩ (Recorded g q pc s)
    let some ins := q.code[pc]? | .error ⟨q.decl.name,some pc,"missing instruction"⟩
    require ⟨q.decl.name,some pc,"unjustified structural permission or fault effect"⟩ (Permitted g notes q pc ins)
    checkInstruction g facts notes q.code.size pc s ins

private theorem checkSite_iff :
    checkSite g facts notes q pc = .ok () ↔ ∀ s, notes.point q.decl.name pc = some s → Site g notes q pc s := by
  cases point : notes.point q.decl.name pc <;> cases ins : q.code[pc]? <;>
    simp [checkSite,Site,point,ins,checkInstruction_iff]

private def checkProc (p : Checked) (notes : Notes) (get : {r // r = (env p · notes.plan)})
    (records : RecordIndex p.records) (q : CheckedProc) : Verdict :=
  let g := get.val q.decl
  have same : g.records = p.records := by unfold g; rw [get.property]; rfl
  letI : Decidable (Signature g) := decideSignature g (same.symm ▸ records)
  let issue := Certification.Failure.mk q.decl.name none
  do
    require (issue "ill-formed slot or signature") (Boundary g notes)
    if body q then
      require (issue "missing or incompatible entry context") (0 < q.code.size ∧ Flows g notes 0 ⟨entry g,none⟩)
      let facts : SlotFacts g := ⟨absentType g Ty.owns rfl,absentType g Ty.isExclusiveView rfl,
        inferInstance,Thunk.mk fun _ => ⟨_,rfl⟩⟩
      each (checkSite g facts notes q) (List.range q.code.size)
    else require (issue "expected a declaration without a body") (q.code.isEmpty = true)

private theorem checkProc_iff (get : {r // r = (env p · notes.plan)}) (records : RecordIndex p.records) :
    checkProc p notes get records q = .ok () ↔ Procedure p notes q := by
  obtain ⟨_,rfl⟩ := get
  cases present : body q <;> simp [checkProc,Procedure,present,checkSite_iff,and_assoc]

private def checkProtocols (p : Checked) (notes : Notes) : Verdict :=
  if protocols p then
    each (fun q => require ⟨q.decl.name,none,"invalid protocol split, transition, or termination"⟩
      (Protocols p q (notes.grants.getD q.decl.name {}) notes.faulty)) p.procs
  else .ok ()

private theorem checkProtocols_iff : checkProtocols p notes = .ok () ↔
    (protocols p → ∀ q ∈ p.procs, Protocols p q (notes.grants.getD q.decl.name {}) notes.faulty) := by
  cases scheduled : protocols p <;> simp [checkProtocols,scheduled]

def check (p : Checked) (root : String) (notes : Notes) : Except Failure Unit := do
  require ⟨root,none,"entry has no Core body"⟩ (Found (p.findProc? root) (fun q => body q))
  require ⟨root,none,"ambiguous procedure or nominal type"⟩
    ((p.procs.map (·.decl.name)).Nodup ∧ (p.records.map (·.name)).Nodup)
  let records := RecordIndex.prepare p.records
  let find : RecordIndex p.records := ⟨fun name => records.get.val name, records.get.property⟩
  each (fun r => @require ⟨root,none,"ill-formed fields of " ++ r.name⟩
    (Nominal p.records r) (decideNominal find r)) p.records
  require ⟨root,none,"unjustified call preservation"⟩ (CallFrame.validates p notes.plan)
  require ⟨root,none,"a stored component lacks a required permission"⟩ (Closed p.records notes.permissions)
  require ⟨root,none,"an aliased input or its forwarded bank is writable"⟩ (Retains p notes.active notes.shared)
  checkProtocols p notes
  each (checkProc p notes (environments p notes.plan) find) p.procs

/-- Both success and rejection agree with the independent typing judgment. -/
theorem check_iff : check p root notes = .ok () ↔ WellTyped p root notes := by
  simp only [check,sequence_iff,require_iff,each_iff,checkProtocols_iff,checkProc_iff,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h,i⟩ => ⟨a,b,c,d,e,f,g,h,i⟩,
    fun t => ⟨t.entry,t.procedures,t.records,t.fields,t.preservation,t.permissions,t.shared,t.grants,t.atProc⟩⟩

end Vive.Core.Typing
