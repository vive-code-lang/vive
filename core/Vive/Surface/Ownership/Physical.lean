-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Surface.Ownership.Carriers
import Vive.Surface.Lowering.Emit

namespace Vive.Surface.Ownership.Physical
open Lowering

/-- An owning field has one physical place. Copyable payloads have one
    place per word in their checked layout. -/
structure Field where
  ty : Ty
  places : Array String
  deriving Inhabited

/-- Both a consuming match and a split provider supply one set of fields
    on each outgoing edge. Release provider words after copying their payload. -/
structure Arm where
  tag : String
  ordinal : Nat
  label : String
  fields : Array Field
  release : Array String := #[]
  deriving Inhabited

def vacant (ty : String) := localSlot ("?:" ++ ty)

def copyWord (s : Site) (source : String) : Emit String := do
  let home ← slot
  moveTo s home source
  return home

private def allocateFields (types : Array Ty) : Emit (Array Field) := do
  let env := (← read).types
  types.mapM fun ty => do return ⟨ty, ← (carriers env ty).mapM vacant⟩

def unpack (s : Site) (ty : Ty) (place : String) : Emit (Array Field) := do
  let fields ← allocateFields (((← read).types.fields ty).map (·.2))
  emit s (["unpack",place] ++ (fields.flatMap (·.places)).toList)
  return fields

def destruct (s : Site) (ty : Ty) (place : String) : Emit (Array Arm) := do
  let mut arms : Array Arm := #[]
  for ((tag,types),ordinal) in ((← read).types.alternatives ty).zipIdx do
    let label ← fresh
    let fields ← allocateFields types
    arms := arms.push {tag, ordinal, label, fields}
  let branches := arms.toList.map fun arm =>
    [arm.tag] ++ (arm.fields.flatMap (·.places)).toList ++ ["->",arm.label]
  emit s (["match",place] ++ (branches.intersperse ["|"]).flatten)
  return arms

/-- A retained input or an enclosing resident already holds the exact view.
    Borrow from an owned place only when this call opens the first loan. -/
def parentView (s : Site) (src carrier : String) : Emit (String × Bool) := do
  let c ← read
  if let some loan := c.residentExits.find? (·.parent == src) then return (loan.adapter,false)
  if c.layout.ownerViews.any (fun i => c.layout.inputs[i]![0]! == src) then return (src,false)
  let child ← vacant carrier
  emit s ["ref.local",child,src]
  return (child,true)

/-- The view lists follow Source argument order. Test them in Core slot
    order without changing when individual loans open or close. -/
private def viewSlots (ids : Array Nat) : {has : Nat → Bool // has = ids.contains} :=
  ⟨Analysis.withMembers ids.size ids.toList id,by funext n; simp [Analysis.withMembers]⟩

def callFrame (s : Site) (p : Provider.CallPlan) (values : Array String)
    (yes no : String) : Emit (Array String × Array String) := do
  -- Index authored inputs once by their physical formal. Allocate loans
  -- before any dependent output slot so its anchor names the exact view.
  let mut inputs := Array.replicate p.formals.size none
  for i in p.inputs, value in values do inputs := inputs.set! i (some value)
  let ownerView := (viewSlots p.ownerViews).val
  let mut opened := #[]
  for (formal,i) in p.formals.zipIdx do
    unless ownerView i do continue
    let (view,localView) ← parentView s inputs[i]!.get! formal.ty.spelling
    inputs := inputs.set! i (some view)
    if localView then opened := opened.push view
  let copied := p.copiedWord
  let wordView := (viewSlots p.wordViews).val
  let mut homes := #[]
  let mut wordViews : Array (String × String) := #[]
  for (f,i) in p.formals.zipIdx do
    if let some src := inputs[i]! then
      if wordView i then
        unless f.ty == .ref .word && f.entry && f.ok && f.err && !Provider.hasLoan f do
          problem s "S_LIBRARY" "invalid checked scalar word reference adapter"
        let home ← copyWord s src
        let child ← vacant f.ty.spelling
        emit s ["ref.local",child,home]
        homes := homes.push child
        wordViews := wordViews.push (child,home)
      -- A val header is not a verified read-only Core effect summary.
      else if f.ty == .word then homes := homes.push (← copyWord s src)
      else homes := homes.push src
    else
      let mut carrier := f.ty.spelling
      if let some r := p.resident then
        if r.output == i && (← read).types.residents[r.role]?.any (·.kind == .anchored) then
          carrier := carrier ++ "@" ++ inputs[p.inputs[r.parentInput]!]!.get!
      homes := homes.push (← vacant carrier)
  if wordViews.isEmpty && copied.isNone then
    emitInvocation s p.callee homes.toList (.branch yes no)
  else
    let accepted ← fresh
    let refused ← fresh
    emitInvocation s p.callee homes.toList (.branch accepted refused)
    -- The result borrows only the ordinary parent, never this key snapshot.
    -- Close the scalar reference before either Source arm or its guards run.
    let item ← copied.mapM fun i => do return (i, ← slot)
    for (label,next,success) in [(accepted,yes,true),(refused,no,false)] do
      mark s label
      for (child,home) in wordViews.reverse do
        emit s ["drop",child]
        emit s ["drop",home]
      if success then
        if let some (itemAt,snapshot) := item then
          -- Materialize the scalar item before any Source continuation; the
          -- element output closes here and stays untouched on refusal.
          let home := homes[itemAt]!
          if p.formals[itemAt]?.any (·.ty == .ref .word) then
            emit s ["ref.word",snapshot,home]
          else
            moveTo s snapshot home
          emit s ["drop",home]
      jump s next
    if let some (itemAt,snapshot) := item then homes := homes.set! itemAt snapshot
  return (homes,opened)

private def freshWordOn (f : Provider.Formal) (success : Bool) : Bool :=
  Provider.outputOn f success && f.ty == .word

/-- Whether either edge carries temporary words that need a copy and release. -/
def needsWordRelease (p : Provider.CallPlan) : Bool :=
  p.copiedWord.isSome || p.formals.any fun f => freshWordOn f true || freshWordOn f false

/-- Provider outputs the caller materializes on one edge: fresh scalar word
    outputs and the checked copied-word snapshot. Each is released only after
    its Surface payload has been copied, while the element reference already
    closed before any Surface continuation. -/
private def materialized? (p : Provider.CallPlan) (formal : Provider.Formal) (index : Nat)
    (success : Bool) : Bool :=
  freshWordOn formal success || (success && p.copiedWord == some index)

/-- A split provider may supply a scalar singleton without a Core slot.
    Project the other fields in order, then identify the temporary words
    that must be released after the caller copies the payload. -/
def providerArms (env : TypeEnv) (ty : Ty) (p : Provider.CallPlan)
    (homes : Array String) (yes no : String) : Arm × Arm :=
  let alternatives := env.alternatives ty
  let project (success : Bool) (tag label : String) : Arm := Id.run do
    let ordinal := (alternatives.findIdx? (·.1 == tag)).get!
    let edge := p.edge success
    let projected := edge.outputs.map fun i => homes[i]!
    let mut offset := 0
    let mut fields : Array Field := #[]
    for t in alternatives[ordinal]!.2 do
      if let some value := edge.singleton then
        if env.isScalar t then
          fields := fields.push ⟨t,#[toString value]⟩
          continue
      let next := offset + Layout.carrierCount env t
      fields := fields.push ⟨t,projected.extract offset next⟩
      offset := next
    let release := p.formals.zipIdx.filterMap fun (f,i) =>
      if materialized? p f i success then some homes[i]! else none
    return {tag,ordinal,label,fields,release}
  (project true "Ok" yes,project false "Err" no)

/-- Forwarding a split result in place leaves no temporary on either exit. -/
theorem releases_empty (p : Provider.CallPlan) (env : TypeEnv) (ty : Ty)
    (homes : Array String) (yes no : String) (h : needsWordRelease p = false) :
    (providerArms env ty p homes yes no).1.release = #[] ∧
    (providerArms env ty p homes yes no).2.release = #[] := by
  simp only [needsWordRelease, Bool.or_eq_false_iff, Array.any_eq_false] at h
  have copied : p.copiedWord = none := by
    cases e : p.copiedWord with
    | none => rfl
    | some i => simp [e] at h
  have each (success : Bool) : p.formals.zipIdx.filterMap (fun (f,i) =>
      if materialized? p f i success then some homes[i]! else none) = #[] := by
    apply Array.eq_empty_iff_forall_not_mem.mpr
    intro v member
    obtain ⟨⟨f,i⟩,hf,selected⟩ := Array.mem_filterMap.mp member
    have ⟨_,hi,eq⟩ := Array.mem_zipIdx hf
    simp only [Nat.zero_add, Nat.sub_zero] at hi eq
    have fresh := h.2 i hi
    cases success <;> simp_all [materialized?]
  exact ⟨each true,each false⟩

end Vive.Surface.Ownership.Physical
