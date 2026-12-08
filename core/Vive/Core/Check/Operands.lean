import Vive.Core.Typing.Type
import Vive.Core.Check.CallAccess
import Vive.Core.Check.SlotNames
import Vive.Core.WordLiteral
import Vive.Core.Requirements.Predicate
import Vive.Core.ScopedRecords

/-! Resolve typed instruction operands and check the permission of a single call argument. -/
namespace Vive.Core

def Check.findProc (p : Program) (name : String) : Result Proc :=
  (findDecl? p.procs Proc.name name).elim (.error s!"unknown procedure '{name}'") .ok

def Check.findRecord (p : Program) (name : String) : Result Record :=
  (findDecl? p.records Record.name name).elim (.error s!"unknown record '{name}'") .ok

open Check

def Check.validTy (p : Program) := validType (findRecord p)

theorem Check.validTy_iff (p : Program) :
    validTy p params localOK ty = .ok () ↔ Typing.Formed (findDecl? p.records Record.name) params localOK ty := by
  rw [validTy, validType_iff]
  have found : (fun n => (findRecord p n).toOption) = findDecl? p.records Record.name := by
    funext n
    unfold findRecord
    cases findDecl? p.records Record.name n <;> rfl
  rw [found]

private def withNamedSlot (d : Proc) (name : String) (found : Nat → Slot → Result α) : Result α :=
  search d.args 0 fun i => search d.locals i fun _ => throw s!"unknown slot '{name}'"
where
  search (slots : List Slot) (i : Nat) (missing : Nat → Result α) : Result α :=
    match slots with
    | [] => missing i
    | slot :: rest => if slot.name == name then found i slot else search rest (i + 1) missing

private theorem search_append {f : Nat → Slot → Result α} (xs ys : List Slot) (k : Nat) :
    withNamedSlot.search name f xs k (fun i => withNamedSlot.search name f ys i miss) =
      withNamedSlot.search name f (xs ++ ys) k miss := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [withNamedSlot.search,ih]

private theorem named_found {f : Nat → Slot → Result α} (ok : withNamedSlot d n f = .ok x) :
    ∃ i s, d.slots[i]? = some s ∧ f i s = .ok x := by
  let fail := fun _ : Nat => (throw s!"unknown slot '{n}'" : Result α)
  have found (xs : List Slot) (k : Nat) (h : withNamedSlot.search n f xs k fail = .ok x) :
      ∃ i s, xs[i]? = some s ∧ f (k+i) s = .ok x := by
    induction xs generalizing k with
    | nil => contradiction
    | cons a xs ih =>
      simp only [withNamedSlot.search] at h
      split at h
      · exact ⟨0,a,rfl,h⟩
      obtain ⟨i,s,m,e⟩ := ih (k+1) h
      exact ⟨i+1,s,m,by rw [show k+(i+1) = k+1+i by omega]; exact e⟩
  unfold withNamedSlot at ok
  rw [search_append] at ok
  simpa only [Nat.zero_add] using found d.slots 0 ok

def Check.slotIndex (d : Proc) (name : String) : Result Nat :=
  withNamedSlot d name fun i _ => pure i

theorem Check.slotIndex_iff (d : Proc) (name : String) (i : Nat) :
    slotIndex d name = .ok i ↔ name ∈ d.slots.map (·.name) ∧ i = (d.slots.map (·.name)).idxOf name := by
  let search := withNamedSlot.search name (fun j _ => pure j)
  let miss := fun _ : Nat => (throw s!"unknown slot '{name}'" : Result Nat)
  have index (xs : List Slot) (k : Nat) :
      search xs k miss = .ok i ↔ name ∈ xs.map (·.name) ∧ i = k + (xs.map (·.name)).idxOf name := by
    induction xs generalizing k with
    | nil => simp [search,withNamedSlot.search,miss,throw]
    | cons x xs ih =>
      simp only [List.map_cons,List.mem_cons,List.idxOf_cons,search,withNamedSlot.search]
      by_cases eq : x.name = name
      · simp [eq,pure,Except.pure,eq_comm]
      · simp [beq_eq_false_iff_ne.mpr eq,Ne.symm eq,ih,search,Nat.add_assoc,Nat.add_comm]
  change search d.args 0 (fun a => search d.locals a miss) = .ok i ↔ _
  rw [show search d.args 0 (fun a => search d.locals a miss) = search d.slots 0 miss from search_append ..,index,Nat.zero_add]

def Check.slotAt (d : Proc) (i : Nat) : Slot := search d.args i
where
  search : List Slot → Nat → Slot
    | [], i => d.locals[i]!
    | slot :: _, 0 => slot
    | _ :: rest, i + 1 => search rest i

private theorem slotAt_spec (d : Proc) (i : Nat) : Check.slotAt d i = d.slots[i]! := by
  have search_eq (xs : List Slot) (j : Nat) :
      Check.slotAt.search d xs j = (xs ++ d.locals)[j]! := by
    induction xs generalizing j with
    | nil => rfl
    | cons slot xs ih =>
      cases j with
      | zero => simp [Check.slotAt.search]
      | succ j => simpa [Check.slotAt.search] using ih j
  exact search_eq d.args i

theorem Check.indexedSlot (d : Proc) (i : Nat) : d.slots.toArray[i]! = Check.slotAt d i := by
  rw [slotAt_spec]
  simp [getElem!_def]

/-- All ordinal reads agree with the caller's declared slots. -/
abbrev Check.Ordinals (d : Proc) := {get : Nat → Slot // get = slotAt d}

namespace Check.Ordinals

abbrev direct (d : Proc) : Ordinals d := ⟨slotAt d,rfl⟩

def ofArray (d : Proc) (slots : Array Slot) (h : slots = d.slots.toArray) : Ordinals d :=
  ⟨fun i => slots[i]!, by subst slots; exact funext (indexedSlot d)⟩

theorem eq_direct (r : Ordinals d) : r = direct d := Subtype.ext r.property

end Check.Ordinals

private partial def scopedTy : Ty → String
  | .var n => "parameter " ++ n
  | .named n [] => "record " ++ n
  | .named n args => n ++ "<" ++ String.intercalate "," (args.map scopedTy) ++ ">"
  | .cell t => "cell<" ++ scopedTy t ++ ">"
  | .buf t => "buffer<" ++ scopedTy t ++ ">"
  | .slots t => "slots<" ++ scopedTy t ++ ">"
  | .slice t => "slice<" ++ scopedTy t ++ ">"
  | .ref t => "ref<" ++ scopedTy t ++ ">"
  | t => t.spelling

private def typeMismatch (slot : Slot) (ty : Ty) : String :=
  let showTy := if slot.ty.spelling == ty.spelling then scopedTy else Ty.spelling
  s!"'{slot.name}': expected {showTy ty}, found {showTy slot.ty}"

def Check.expectTy (slot : Slot) (ty : Ty) : Result Unit := do
  unless slot.ty == ty do throw (typeMismatch slot ty)

def Check.typedSlot (d : Proc) (name : String) (ty : Ty) : Result Nat :=
  withNamedSlot d name fun i slot => do
    expectTy slot ty
    return i

/-- The typed lookup tests the type of the same first slot selected by
    the ordinary lookup, even if another slot has the same name. -/
theorem Check.typedSlot_iff (d : Proc) (name : String) (ty : Ty) (i : Nat) :
    typedSlot d name ty = .ok i ↔ slotIndex d name = .ok i ∧ (slotAt d i).ty = ty := by
  let missing := fun _ : Nat => (throw s!"unknown slot '{name}'" : Result Nat)
  let check := fun (k : Nat) (slot : Slot) => do expectTy slot ty; return k
  let get := fun (k : Nat) (_ : Slot) => (pure k : Result Nat)
  have found (xs : List Slot) (k : Nat) (eq : d.slots.drop k = xs) :
      withNamedSlot.search name check xs k missing = .ok i ↔
        withNamedSlot.search name get xs k missing = .ok i ∧ (slotAt d i).ty = ty := by
    induction xs generalizing k with
    | nil => simp [withNamedSlot.search,missing,throw]
    | cons s xs ih =>
      by_cases same : s.name == name
      · have at_ : d.slots[k]? = some s := by
          have z := congrArg (fun (ys : List Slot) => ys[0]?) eq
          simpa using z
        have selected : slotAt d k = s := by simp [slotAt_spec,getElem!_def,at_]
        simp only [withNamedSlot.search,same,↓reduceIte,check,get]
        by_cases typed : s.ty = ty
        · simp [expectTy,typed,pure,Except.pure,bind,Except.bind]
          rintro rfl
          rw [selected,typed]
        · simp [expectTy,typed,pure,Except.pure,bind,Except.bind,throw]
          rintro rfl
          rw [selected]
          exact typed
      · have tail_ : d.slots.drop (k+1) = xs := by rw [←List.drop_drop,eq]; rfl
        simpa only [withNamedSlot.search,if_neg same] using ih (k+1) tail_
  unfold typedSlot slotIndex withNamedSlot
  rw [search_append,search_append]
  exact found d.slots 0 (by simp)

theorem Check.typedSlot_found (ok : typedSlot d name ty = .ok i) : ∃ s, d.slots[i]? = some s ∧ s.ty = ty := by
  obtain ⟨j,s,cell,read⟩ := named_found ok
  simp only [expectTy] at read
  split at read
  · rename_i match_
    cases read
    exact ⟨s,cell,eq_of_beq match_⟩
  · contradiction

def Check.wordArg (d : Proc) (s : String) : Result Arg := do
  if let some value ← wordLiteral? s then return .lit value
  return .reg (← typedSlot d s .word)

def Check.floatSlot (d : Proc) (name : String) : Result (Nat × IEEE.Precision) :=
  withNamedSlot d name fun i slot => do
    let .fp prec := slot.ty | throw s!"'{name}' must have type f32 or f64"
    return (i,prec)

def Check.loanTarget (d : Proc) (n : String) (ty : Ty) : Result Nat := do
  let dst ← typedSlot d n ty
  if dst < d.args.length && (slotAt d dst).origins.isNone then throw "a borrowed parameter cannot be rebound"
  return dst

def Check.localRef (d : Proc) (n : String) (elem : Ty) := loanTarget d n (.ref elem)

def Check.malformedInstruction (words : List String) : Result Op :=
  throw s!"unknown or malformed instruction '{String.intercalate " " words}'"

/-- One slot namespace for all operands resolved in a procedure body. -/
structure Check.OperandScope where
  decl : Proc
  slots : Array Slot
  arguments : Nat
  private names : Std.HashMap String Nat

namespace Check.OperandScope

def ofProc (d : Proc) : OperandScope :=
  let slots := d.slots.toArray
  ⟨d,slots,d.args.length,SlotNames.build slots⟩

def fromNames (d : Proc) (slots : Array Slot) (names : SlotNames slots) : OperandScope :=
  ⟨d,slots,d.args.length,names.val⟩

theorem fromNames_eq {slots : Array Slot} {d : Proc} (names : SlotNames slots) (h : slots = d.slots.toArray) :
    fromNames d slots names = ofProc d := by
  simp only [ofProc,fromNames,names.property,h]

def index (scope : OperandScope) (name : String) : Result Nat :=
  scope.names[name]?.elim (.error s!"unknown slot '{name}'") pure

def slot (scope : OperandScope) (i : Nat) := scope.slots[i]!

def typed (scope : OperandScope) (name : String) (ty : Ty) : Result Nat := do
  let i ← scope.index name
  expectTy (scope.slot i) ty
  return i

def word (scope : OperandScope) (text : String) : Result Arg := do
  if let some n ← wordLiteral? text then return .lit n
  return .reg (← scope.typed text .word)

def float (scope : OperandScope) (name : String) : Result (Nat × IEEE.Precision) := do
  let i ← scope.index name
  let .fp prec := (scope.slot i).ty | throw s!"'{name}' must have type f32 or f64"
  return (i,prec)

def loan (scope : OperandScope) (name : String) (ty : Ty) : Result Nat := do
  let i ← scope.typed name ty
  if i < scope.arguments && (scope.slot i).origins.isNone then throw "a borrowed parameter cannot be rebound"
  return i

def ref (scope : OperandScope) (name : String) (ty : Ty) := scope.loan name (.ref ty)

end Check.OperandScope

/-- Check a single slot against the permission of a call formal. -/
def Check.checkCallType (d : Proc) (i : Nat) (formal : Ty) (read : Ordinals d := .direct d) : Result Unit :=
  let slot := read.val i
  if formal.acceptsCallArg slot.ty then .ok () else .error (typeMismatch slot formal)

def checkCallArg (d : Proc) (indices : List Nat) (i : Nat) (formal : Ty) : Result Unit :=
  if formal.requiresUniqueActual && indices.count i > 1 then .error "duplicate slot in call"
  else checkCallType d i formal

/-- The concrete invocation checker grants only the formal's permission, and
    an owning or exclusive whole-view formal cannot share a repeated actual. -/
theorem checkCallArg_admitted {d : Proc} {indices : List Nat} {i : Nat} {formal : Ty}
    (ok : checkCallArg d indices i formal = .ok ()) :
    (formal.requiresUniqueActual && indices.count i > 1) = false ∧
    formal.acceptsCallArg d.slots[i]!.ty = true := by
  simp only [checkCallArg, checkCallType, Ordinals.direct, slotAt_spec] at ok
  split at ok
  · cases ok
  · split at ok
    · simp_all [slotAt_spec]
    · cases ok

end Vive.Core
