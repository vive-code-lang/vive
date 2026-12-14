-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ReferenceFacts
import Vive.Core.Reference.SlotRelation
import Vive.Core.Reference.Interleaving.Memory
import Vive.Core.Reference.Interleaving.Layouts
import Vive.Core.Reference.Interleaving.Values
import Vive.Core.Typing.Objects

namespace Vive.Core.Reference.Interleaving

/-- Only incoming word storage has a return token. A captured span
    retains the same words without consuming another input. -/
inductive WordHome where
  | owner | span | capture
  deriving DecidableEq, Hashable, Inhabited, Repr

def WordHome.holds (home : WordHome) (v : Option Value) : Prop :=
  if home = .owner then ∃ id xs, v = some (.owner id xs) else ∃ xs, v = some (.span xs)

theorem WordHome.readable (h : WordHome.holds home v) :
    (∃ xs, v = some (.span xs)) ∨ (∃ id xs, v = some (.owner id xs)) := by
  unfold holds at h
  split at h <;> first | exact .inl h | exact .inr h

deriving instance Hashable for ObjectShape

/-- A local field or window can have a different stride from its input. -/
structure Descriptor where
  root : Nat
  write : Bool
  rootWidth : Nat
  width : Nat
  deriving DecidableEq, Hashable, Inhabited, Repr

/-- An owner or loan carries its formal index across moves and
    product opening. A derived loan records the input it borrows. -/
inductive Cell where
  | empty
  | scalar (kind : Scalar)
  | decoded (shape : ObjectShape)
  | product (fields : List Scalar)
  | localRef (fields : Fields)
  | reference (i : Nat) (fields : Fields)
  | slice (i : Nat) (fields : Fields)
  | derived (i : Nat) (fields : Fields)
  | words (i : Nat) (home : WordHome)
  | bytes (i : Nat) (write : Bool) (width : Nat)
  | alias (view : Descriptor)
  | owned (i : Nat)
  | boxed (i : Nat)
  | payload (i : Nat)
  deriving DecidableEq, Hashable, Inhabited, Repr

def Cell.token : Cell → Option Nat
  | .words i home => if home = .capture then none else some i
  | .reference i _ | .slice i _ | .bytes i _ _ | .owned i | .boxed i | .payload i => some i
  | _ => none

def Cell.present (c : Cell) := c != .empty

def Cell.fields? : Cell → Option Fields
  | .reference _ fields | .derived _ fields | .localRef fields => some fields
  | _ => none

def Cell.view? : Cell → Option Descriptor
  | .bytes i w n => some ⟨i,w,n,n⟩
  | .alias v => some v
  | _ => none

def Cell.capture? : Cell → Option Cell
  | .bytes i false w => some (.alias ⟨i,false,w,w⟩)
  | .alias v => some (.alias {v with write := false})
  | .words i .span | .words i .capture => some (.words i .capture)
  | _ => none

def Cell.data? : Cell → Option Entry.Data
  | .scalar k => some (.scalar k)
  | .product fields => some (.product fields)
  | _ => none

abbrev Row := Array Cell

/-- The stored length of a typed descriptor counts objects. Permissions
    cover the full byte extent, even when a worker only reads one field. -/
def Cell.width : Cell → Nat
  | .bytes _ _ n => n
  | .alias v => v.width
  | _ => 1

abbrev Widths := Nat → Nat

def widths (row : Row) : Widths := fun i => row[i]!.width

/-- Permissions must also cover the original descriptor when the layout has width zero. -/
def extent (width : Nat) (v : ByteView) := v.extent (max 1 width)

@[simp] theorem extent_bytes (v : ByteView) : extent 1 v = v := rfl

theorem extent_contains (n : Nat) (v : ByteView) : ByteOrigin.Within (extent n v) v :=
  v.extent_mono (Nat.le_max_left 1 n)

theorem extent_within (n : Nat) (part : ByteOrigin.Within v w) :
    ByteOrigin.Within (extent n v) (extent n w) :=
  part.scale (by omega) (by omega)

/-- Enumerate the return tokens without allocating a list of all slots. -/
def tokens (a : Row) := a.foldr (fun c rest => match c.token with | some i => i :: rest | none => rest) []

theorem tokens_toList (a : Row) : tokens a = a.toList.filterMap Cell.token := by
  rw [tokens,←Array.foldr_toList,←List.foldr_cons_nil (l := a.toList.filterMap Cell.token),List.foldr_filterMap]
  congr 1
  funext c rest; cases c.token <;> rfl

def Scalar.integer (d : IntDomain) : Scalar := if d == .octet then .octet else .word

def Scalar.ofType : Ty → Option Scalar
  | .integer d => some (.integer d.storage)
  | .word | .boolean => some .word
  | .octet => some .octet
  | _ => none

private def fieldKind (records : List Record) : Ty → List Nat → Option Scalar
  | t, [] => Scalar.ofType t
  | .named n args, i :: rest => do
    let r ← records.find? (·.name == n)
    let field ← (r.fieldsAt args)[i]?
    fieldKind records field.ty rest
  | _, _ => none

private def projected (q : CheckedProc) : List (List Nat) :=
  (q.code.filterMap fun
    | .step (.scalar _ (.project _ ⟨true,fields⟩)) .. => some fields
    | _ => none).toList.eraseDups

private def singleField (records : List Record) : Ty → Bool
  | .array n _ => n == 1
  | .named name _ => (records.find? (·.name == name)).any fun r =>
    !r.isHostOwned && !r.isHostView && r.cases.isEmpty && (r.fields matches [_])
  | _ => false

/-- A worker that can return a move-only record must preserve its exact
    payload. If both exits carry only scalars, it can consume the record. -/
@[inline] def scalarFields? (records : List Record) (ty : Ty) (worker? : Option Proc := none) : Option (List Scalar) := do
  let .named n params := ty | none
  let r ← records.find? (·.name == n)
  guard (r.cases.isEmpty && !r.isHostOwned && !r.isHostView)
  guard (worker?.all fun d => r.derives.contains .duplicate || d.args.all fun s =>
    (Scalar.ofType s.ty).isSome || (!d.liveOnExit true s && !d.liveOnExit false s))
  (r.fieldsAt params).mapM (fun field => Scalar.ofType field.ty)

def kind (records : List Record) (worker : Proc) (paths : Thunk (List (List Nat))) (ty : Ty) (i : Nat) : Cell :=
  if let some t := Scalar.ofType ty then .scalar t else
  let fields t := paths.get.filterMap fun path => (fieldKind records t path.reverse).map (path,·)
  match ty with
  | .bytes => .bytes i false 1
  | .mutbytes => .bytes i true 1
  | .packedBytes w _ => .bytes i w 1
  | .view w t => .bytes i w (objectWidth records t)
  | .span => .words i .span
  | .owner => .words i .owner
  | .ref t => .reference i (fields t)
  | .slice t => .slice i (fields t)
  | _ => if let some ks := scalarFields? records ty (some worker) then .product ks
         else if singleField records ty then .boxed i else .owned i

def inputs (p : Checked) (q : CheckedProc) : Row :=
  -- Only live references and slices need projection paths. Share their scan.
  let paths := Thunk.mk fun _ =>
    if q.code.any (· matches .step (.call ..) .. | .step .joinStart ..) then
      ((q :: p.procs).flatMap projected).eraseDups else projected q
  q.decl.args.toArray.mapIdx fun i s => if s.live then kind p.records q.decl paths s.ty i else .empty

theorem inputs_borrowed (i : Fin q.decl.args.length) (borrowed : q.decl.args[i].ty.isBorrowed = true) :
    (inputs p q)[i.val]! = .empty ∨ (inputs p q)[i.val]!.token = some i.val := by
  rw [getElem!_pos _ _ (by simp [inputs,i.isLt])]
  simp only [inputs,Array.getElem_mapIdx,List.getElem_toArray]
  split
  · right
    generalize q.decl.args[i].ty = ty at borrowed ⊢
    cases ty <;> first | contradiction | rfl
  · exact .inl rfl

theorem grantWidth {row : Row} {i : Nat} (h : row[i]! = .bytes j true n) : widths row i = n := by
  simp [widths,h,Cell.width]

def editableAt (d : Proc) (i : Nat) := d.slots[i]!.ty.isExclusiveView

theorem inputs_mutable {i : Nat} (grant : (inputs p q)[i]! = .bytes i true n) : editableAt q.decl i := by
  unfold editableAt
  have inside : i < (inputs p q).size := by
    by_cases h : i < (inputs p q).size
    · exact h
    · rw [getElem!_neg (inputs p q) i h] at grant; contradiction
  have arg : i < q.decl.args.length := by simpa [inputs] using inside
  rw [getElem!_pos (inputs p q) i inside] at grant
  simp only [inputs,Array.getElem_mapIdx,List.getElem_toArray] at grant
  rw [getElem!_pos q.decl.slots i (by simp [Proc.slots];omega)]
  simp only [Proc.slots,List.getElem_append_left arg]
  split at grant <;> try contradiction
  have fromKind {paths : Thunk (List (List Nat))} {ty : Ty} (w : kind p.records q.decl paths ty i = .bytes i true n) :
      ty.isExclusiveView := by
    cases ty <;> simp [kind,Scalar.ofType] at w ⊢ <;> repeat' (first | contradiction | split at w)
    all_goals simp_all [Ty.isExclusiveView]
  exact fromKind grant

def Cell.holds (args : Slots) (value : Option Value) : Cell → Prop
  | .empty => value = none
  | .scalar k => ∃ x, value = some x ∧ k.accepts x
  | .decoded obj => ∃ v, value = some v ∧ ∃ data off, readObject obj data off = some v
  | .product ks => ∃ xs, value = some (.record xs) ∧ Entry.Values ks xs
  | .localRef fields => ∃ x, value = some (.reference x) ∧ fields.accepts x
  | .reference i fields => ∃ x, args[i]! = some (.reference x) ∧ value = args[i]! ∧ fields.accepts x
  | .slice i fields => ∃ xs lo hi, args[i]! = some (.slice xs lo hi) ∧ value = args[i]! ∧
      ∀ (index : Nat) v, (xs.toSubarray lo hi)[index]? = some v → fields.accepts v
  | .derived i fields => ∃ xs lo hi, ∃ (index : Nat) (x : Value), args[i]! = some (.slice xs lo hi) ∧ value = some (.reference x) ∧
      (xs.toSubarray lo hi)[index]? = some x ∧ fields.accepts x
  | .bytes i _ _ => ∃ v, args[i]! = some (.byteView v) ∧ value = args[i]!
  | .alias a => ∃ root current, args[a.root]! = some (.byteView root) ∧ value = some (.byteView current) ∧
      ByteOrigin.Within (extent a.rootWidth root) (extent a.width current)
  | .words i home => value = args[i]! ∧ home.holds value
  | .owned i => value = args[i]! ∧ value.isSome = true
  | .boxed i => ∃ x, args[i]! = some (.record [x]) ∧ value = args[i]!
  | .payload i => ∃ x, args[i]! = some (.record [x]) ∧ value = some x

theorem Cell.occupation {cell : Cell} (h : cell.holds args v) : v.isSome = cell.present := by
  cases cell <;> simp only [holds] at h <;> simp [present]
  case empty => simp [h]
  case scalar | product | decoded | localRef => obtain ⟨_,rfl,_⟩ := h; rfl
  case reference => obtain ⟨_,hv,rfl,_⟩ := h; simp [hv]
  case slice => obtain ⟨_,_,_,hv,rfl,_⟩ := h; simp [hv]
  case derived => obtain ⟨_,_,_,_,_,_,rfl,_⟩ := h; rfl
  case bytes => obtain ⟨_,hv,rfl⟩ := h; simp [hv]
  case alias => obtain ⟨_,_,_,rfl,_⟩ := h; rfl
  case words => rcases WordHome.readable h.2 with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> rfl
  case owned => exact h.2
  case boxed => obtain ⟨_,hv,rfl⟩ := h; simp [hv]
  case payload => obtain ⟨_,_,rfl⟩ := h; rfl

abbrev Realizes (args : Slots) (row : Row) (s : Slots) :=
  SlotRelation (fun c v => Cell.holds args v c) row s

private theorem kind_token (seen : (kind records worker paths ty i).holds args (some x))
    (linear : ∀ t : Entry.Data, ¬t.accepts x) : (kind records worker paths ty i).token = some i := by
  unfold kind at seen ⊢
  split <;> rename_i found
  · rw [found] at seen
    obtain ⟨_,same,shape⟩ := seen
    cases same
    exact (linear (.scalar _) shape).elim
  · split <;> try rfl
    split <;> rename_i fields
    · simp only [found,fields] at seen
      obtain ⟨_,same,shape⟩ := seen
      cases same
      exact (linear (.product _) shape).elim
    · split <;> rfl

/-- An input containing anything beyond scalar data carries its own index. -/
theorem Realizes.incoming (ready : Realizes args (inputs p q) args)
    (live : args[i]! = some x) (linear : ∀ t : Entry.Data, ¬t.accepts x) : i ∈ tokens (inputs p q) := by
  have valid : i < (inputs p q).size := by
    rw [ready.size]
    by_cases h : i < args.size
    · exact h
    · rw [getElem!_neg args i h] at live; contradiction
  have cell := ready.slot i
  rw [live,getElem!_pos (inputs p q) i valid] at cell
  rw [tokens_toList]
  refine List.mem_filterMap.mpr ⟨(inputs p q)[i],by simp,?_⟩
  simp only [inputs,Array.getElem_mapIdx,List.getElem_toArray] at cell ⊢
  split at cell <;> rename_i occupied
  · rw [if_pos occupied]; exact kind_token cell linear
  · contradiction

theorem Realizes.put (h : Realizes args a s) (i : Nat) (value : cell.holds args v) :
    Realizes args (a.set! i cell) (s.set! i v) :=
  SlotRelation.put h i value

/-- Compiler-generated view copies point at their original input.
    Creating a copy never duplicates the input's linear token. -/
private def initializedCell (a : Row) (slot : Slot) :=
  match slot.byteSource with
  | some (.input i) => a[i]!.capture?.getD .empty
  | _ => Cell.empty

def knownLocals (q : CheckedProc) (row : Row) := q.decl.locals.all fun slot =>
  match slot.byteSource with
  | some (.input i) => row[i]!.capture?.isSome
  | none => true
  | some (.literal _) => false

def withLocals (q : CheckedProc) (row : Row) := row ++ q.decl.locals.toArray.map (initializedCell row)

theorem Realizes.enter (h : Realizes args a s) (valid : knownLocals q a) :
    Realizes args (withLocals q a) (entrySlots q s) := by
  apply SlotRelation.enter h q (initializedCell a)
  intro value declared
  have legal := List.all_eq_true.mp valid value declared
  unfold initializedCell initialLocal
  cases chosen : value.byteSource with
  | none => rfl
  | some source =>
    cases source with
    | literal _ => simp_all
    | input j =>
      have shape := h.slot j
      cases ty : a[j]! <;> simp [chosen,ty,Cell.capture?] at legal ⊢
      case words k home =>
        rw [ty] at shape
        cases home <;> try contradiction
        all_goals
          obtain ⟨original,xs,hv⟩ := shape
          simp only [Cell.capture?,initialView,← CallInventory.value_eq_join,hv,Option.filter_some,Value.isView,ite_true]
          exact ⟨hv.symm.trans original,_,rfl⟩
      case bytes k write n =>
        cases write <;> try contradiction
        rw [ty] at shape
        obtain ⟨v,hv,original⟩ := shape
        simp only [Cell.capture?,initialView,← CallInventory.value_eq_join,original,hv,Option.filter_some,Value.isView,ite_true]
        exact ⟨v,v,hv,rfl,.refl _⟩
      case alias =>
        rw [ty] at shape
        obtain ⟨_,v,hv,original,within⟩ := shape
        simp only [initialView,← CallInventory.value_eq_join,original,Option.filter_some,Value.isView,ite_true]
        exact ⟨_,v,hv,rfl,within⟩

theorem Realizes.gather (h : Realizes args a s) (xs : List Nat) :
    Realizes args (gatherArgs a xs) (gatherArgs s xs) :=
  SlotRelation.gather h xs

def vacate (a : Row) (xs : List Nat) := xs.foldl (fun row i => row.set! i .empty) a

theorem Realizes.vacate (h : Realizes args a s) (xs : List Nat) :
    Realizes args (vacate a xs) (moveArgs s xs) :=
  SlotRelation.clear h xs Cell.empty none rfl

def reads (sizes : Widths) (args : Slots) (r : ByteRegion) (i : Nat) : Prop :=
  ∃ (pos : Nat) (v : ByteView), args[pos]! = some (.byteView v) ∧ covers (extent (sizes pos) v) r i

def writes (row : Row) (args : Slots) (r : ByteRegion) (i : Nat) : Prop :=
  ∃ (pos n : Nat) (v : ByteView), row[pos]! = .bytes pos true n ∧ args[pos]! = some (.byteView v) ∧ covers (extent n v) r i

def Backed (sizes : Widths) (args : Slots) (m : Memory) : Prop :=
  ∀ (i : Nat) v, args[i]! = some (.byteView v) → valid m (extent (sizes i) v)

theorem Backed.kept (held : Backed sizes args m) (step : Confined allowed m n) : Backed sizes args n :=
  fun i v h => step.valid (held i v h)

end Vive.Core.Reference.Interleaving
