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
  deriving DecidableEq, Inhabited, Repr

def WordHome.holds (home : WordHome) (v : Option Value) : Prop :=
  if home = .owner then ∃ id xs, v = some (.owner id xs) else ∃ xs, v = some (.span xs)

theorem WordHome.readable (h : WordHome.holds home v) :
    (∃ xs, v = some (.span xs)) ∨ (∃ id xs, v = some (.owner id xs)) := by
  unfold holds at h
  split at h <;> first | exact .inl h | exact .inr h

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
  | value (d : Entry.Data)
  | localRef (d : Entry.Data)
  | reference (i : Nat) (fields : Fields)
  | slice (i : Nat) (fields : Fields)
  | derived (i : Nat) (fields : Fields)
  | subslice (i : Nat) (fields : Fields)
  | localSpan
  | localSlice (d : Entry.Data)
  | words (i : Nat) (home : WordHome)
  | bytes (i : Nat) (write : Bool) (width : Nat)
  | alias (view : Descriptor)
  | owned (i : Nat)
  | boxed (i : Nat) (item : Option Entry.Data)
  | payload (i : Nat) (item : Option Entry.Data)
  deriving DecidableEq, Inhabited, Repr

@[inline] def Cell.token : Cell → Option Nat
  | .words i home => if home = .capture then none else some i
  | .reference i _ | .slice i _ | .bytes i _ _ | .owned i | .boxed i _ | .payload i _ => some i
  | _ => none

def Cell.present (c : Cell) := c != .empty

def Cell.view? : Cell → Option Descriptor
  | .bytes i w n => some ⟨i,w,n,n⟩
  | .alias v => some v
  | _ => none

def Cell.capture? : Cell → Option Cell
  | .bytes i false w => some (.alias ⟨i,false,w,w⟩)
  | .alias v => some (.alias {v with write := false})
  | .localSpan => some .localSpan
  | .words i .span | .words i .capture => some (.words i .capture)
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

private def projected (q : CheckedProc) : List (List Nat) :=
  (q.code.filterMap fun
    | .step (.scalar _ (.project _ ⟨true,fields⟩)) .. | .step (.borrow _ _ ⟨true,fields⟩) .. => some fields
    | .step (.caseOf _ _ _ true) .. | .step (.scalar _ (.tag _ true)) .. => some []
    | _ => none).toList.eraseDups

def projections (qs : List CheckedProc) := (qs.flatMap projected).eraseDups

def singleField? (records : List Record) : Ty → Option Ty
  | .array 1 t => some t
  | .named name ps => do
    let r ← records.find? (·.name == name)
    guard (!r.isHostOwned && !r.isHostView && r.cases.isEmpty)
    let [field] := r.fieldsAt ps | none
    return field.ty
  | _ => none

/-- A live move-only input crossing a worker return needs its exact payload.
    Otherwise, describe plain records by their members, without a C layout. -/
def Entry.Data.ofType (records : List Record) (ty : Ty) (worker? : Option Proc := none) : Option Entry.Data := do
  match ty with
  | .named n params =>
    let r ← records.find? (·.name == n)
    guard (!r.isHostOwned && !r.isHostView)
    guard (worker?.all fun d => r.derives.contains .duplicate || d.args.all fun s =>
      (Scalar.ofType s.ty).isSome || (!d.liveOnExit true s && !d.liveOnExit false s))
    unless r.cases.isEmpty do
      return .choice (← (r.payloadTypes params).mapM fun ts => do
        return .product (← ts.mapM fun t => Entry.Data.ofType records t none))
    return .product (← (r.fieldsAt params).mapM fun f => Entry.Data.ofType records f.ty none)
  | .array n t => return .array n (← Entry.Data.ofType records t worker?)
  | t => return .scalar (← Scalar.ofType t)
partial_fixpoint

private def fieldKind (records : List Record) : Ty → List Nat → Option Entry.Data
  | t, [] => Entry.Data.ofType records t
  | .array n t, i :: rest => if i < n then fieldKind records t rest else none
  | .named n args, i :: rest => do
    let r ← records.find? (·.name == n)
    -- Variant fields only exist after selecting the active arm.
    guard r.cases.isEmpty
    let field ← (r.fieldsAt args)[i]?
    fieldKind records field.ty rest
  | _, _ => none

def selectedFields (records : List Record) (paths : Thunk (List (List Nat))) (t : Ty) : Fields :=
  -- An indexed loan and a length read both use the whole fixed array.
  let selected := if t matches .array .. then paths.get.insert [] else paths.get
  selected.filterMap fun path => (fieldKind records t path.reverse).map (path,·)

def kind (records : List Record) (worker : Proc) (paths : Thunk (List (List Nat))) (ty : Ty) (i : Nat) : Cell :=
  match ty with
  | .bytes | .mutbytes | .packedBytes .. => .bytes i ty.isExclusiveView 1
  | .view w t => .bytes i w (objectWidth records t)
  | .span => .words i .span
  | .owner => .words i .owner
  | .ref t => .reference i (selectedFields records paths t)
  | .slice t => .slice i (selectedFields records paths t)
  | _ => if let some d := Entry.Data.ofType records ty (some worker) then .value d
         else if let some field := singleField? records ty then .boxed i (Entry.Data.ofType records field)
         else .owned i

def inputs (p : Checked) (q : CheckedProc) : Row :=
  -- Only live references and slices need projection paths. Share their scan.
  let paths := Thunk.mk fun _ =>
    if q.code.any (· matches .step (.call ..) .. | .step .joinStart ..) then
      projections (q :: p.procs) else projected q
  q.decl.args.toArray.mapIdx fun i s => if s.live then kind p.records q.decl paths s.ty i else .empty

theorem inputs_borrowed (i : Fin q.decl.args.length) (borrowed : q.decl.args[i].ty.isBorrowed = true) :
    (inputs p q)[i.val]! = .empty ∨ (inputs p q)[i.val]!.token = some i.val := by
  rw [getElem!_pos _ _ (by simp [inputs,i.isLt])]
  simp only [inputs,Array.getElem_mapIdx,List.getElem_toArray]
  split
  · right
    generalize q.decl.args[i].ty = ty at borrowed ⊢
    cases ty <;> first | contradiction | rfl | simp [kind,Entry.Data.ofType,Scalar.ofType,singleField?,Cell.token]
  · exact .inl rfl

theorem grantWidth {row : Row} {i : Nat} (h : row[i]! = .bytes j true n) : widths row i = n := by
  simp [widths,h,Cell.width]

theorem inputs_mutable {i : Nat} (grant : (inputs p q)[i]! = .bytes i true n) : Hosted.editable q.decl i := by
  simp only [Hosted.editable,Check.slotAt_eq]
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
    cases ty <;> simp [kind] at w ⊢ <;> repeat' (first | contradiction | split at w)
    all_goals simp_all [Ty.isExclusiveView]
  exact fromKind grant

namespace Entry

/-- The caller can lend a complete plain value or just the fields
    read from a record with opaque members. -/
inductive Referent where
  | plain (d : Data)
  | fields (fs : Fields)
  deriving DecidableEq

def Referent.accepts (r : Referent) : Value → Prop :=
  match r with
  | .plain d => d.accepts
  | .fields fs => fs.accepts

def Referent.sliced (d : Referent) (v : Option Value) :=
  ∃ xs lo hi, v = some (.slice xs lo hi) ∧
    ∀ (i : Nat) x, (xs.toSubarray lo hi)[i]? = some x → d.accepts x

def Referent.borrowed (d : Referent) : Option Value → Prop
  | some (.reference x) => d.accepts x
  | _ => False

theorem Referent.target {d : Referent} (held : d.borrowed v) : ∃ x, v = some (.reference x) ∧ d.accepts x := by
  unfold borrowed at held
  split at held <;> first | exact ⟨_,rfl,held⟩ | contradiction

abbrev Data.borrowed (d : Data) := (Referent.plain d).borrowed
abbrev Data.sliced (d : Data) := (Referent.plain d).sliced

theorem Data.target {d : Data} (held : d.borrowed v) : ∃ x, v = some (.reference x) ∧ d.accepts x :=
  Referent.target held

end Entry

/-- Even after further slicing, each element is a resident of the
    original input. The worker keeps the input token separately. -/
def Cell.resident (args : Slots) (i : Nat) (fields : Fields) (value : Option Value) :=
  ∃ xs lo hi, ∃ (index : Nat) (x : Value), args[i]! = some (.slice xs lo hi) ∧ value = some (.reference x) ∧
    (xs.toSubarray lo hi)[index]? = some x ∧ fields.accepts x

def Cell.holds (args : Slots) (value : Option Value) : Cell → Prop
  | .empty => value = none
  | .value d => ∃ x, value = some x ∧ d.accepts x
  | .localRef d => d.borrowed value
  | .reference i fields => ∃ x, args[i]! = some (.reference x) ∧ value = args[i]! ∧ fields.accepts x
  | .slice i fields => ∃ xs lo hi, args[i]! = some (.slice xs lo hi) ∧ value = args[i]! ∧
      ∀ (index : Nat) v, (xs.toSubarray lo hi)[index]? = some v → fields.accepts v
  | .derived i fields => resident args i fields value
  | .subslice i fields => ∃ xs lo hi, value = some (.slice xs lo hi) ∧
      ∀ (j : Nat) x, (xs.toSubarray lo hi)[j]? = some x → resident args i fields (some (.reference x))
  | .localSlice t => t.sliced value
  | .localSpan => ∃ xs, value = some (.span xs)
  | .bytes i _ _ => ∃ v, args[i]! = some (.byteView v) ∧ value = args[i]!
  | .alias a => ∃ root current, args[a.root]! = some (.byteView root) ∧ value = some (.byteView current) ∧
      ByteOrigin.Within (extent a.rootWidth root) (extent a.width current)
  | .words i home => value = args[i]! ∧ home.holds value
  | .owned i => value = args[i]! ∧ value.isSome = true
  | .boxed i item => ∃ x, args[i]! = some (.record [x]) ∧ value = args[i]! ∧ ∀ d ∈ item, d.accepts x
  | .payload i item => ∃ x, args[i]! = some (.record [x]) ∧ value = some x ∧ ∀ d ∈ item, d.accepts x

theorem Cell.occupation {cell : Cell} (h : cell.holds args v) : v.isSome = cell.present := by
  cases cell <;> simp only [holds] at h <;> simp [present]
  case empty => simp [h]
  case localRef => obtain ⟨_,rfl,_⟩ := Entry.Data.target h; rfl
  case value => obtain ⟨_,rfl,_⟩ := h; rfl
  case reference => obtain ⟨_,hv,rfl,_⟩ := h; simp [hv]
  case slice => obtain ⟨_,_,_,hv,rfl,_⟩ := h; simp [hv]
  case derived => obtain ⟨_,_,_,_,_,_,rfl,_⟩ := h; rfl
  case bytes => obtain ⟨_,hv,rfl⟩ := h; simp [hv]
  case alias => obtain ⟨_,_,_,rfl,_⟩ := h; rfl
  case subslice | localSlice => obtain ⟨_,_,_,rfl,_⟩ := h; rfl
  case localSpan => obtain ⟨_,rfl⟩ := h; rfl
  case words => rcases WordHome.readable h.2 with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> rfl
  case owned => exact h.2
  case boxed => obtain ⟨_,hv,rfl,_⟩ := h; simp [hv]
  case payload => obtain ⟨_,_,rfl,_⟩ := h; rfl

abbrev Realizes (args : Slots) (row : Row) (s : Slots) :=
  SlotRelation (fun c v => Cell.holds args v c) row s

private theorem kind_token (seen : (kind records worker paths ty i).holds args (some x))
    (linear : ∀ t : Entry.Data, ¬t.accepts x) : (kind records worker paths ty i).token = some i := by
  unfold kind at seen ⊢
  split <;> try rfl
  split <;> rename_i fields
  · simp only [fields] at seen
    obtain ⟨_,same,shape⟩ := seen
    cases same
    exact (linear _ shape).elim
  · split <;> rfl

/-- An input whose value cannot be described as ordinary data carries its own index. -/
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

namespace Copies
variable {α : Type} [Inhabited α] (copy : α → Option α) (literal : ByteLiteral → Option α)

@[inline] private def source (a : Array α) : ByteSource → Option α
  | .input i => copy a[i]!
  | .literal b => literal b

@[inline] def known (q : CheckedProc) (a : Array α) := q.decl.locals.all fun slot =>
  slot.byteSource.all (fun src => (source copy literal a src).isSome)

@[inline] def locals (empty : α) (q : CheckedProc) (a : Array α) :=
  a ++ q.decl.locals.toArray.map fun slot => (slot.byteSource.bind (source copy literal a)).getD empty

theorem enter {rel : α → Option Value → Prop} (h : SlotRelation rel a s)
    (allowed : known copy literal q a) (vacant : rel blank none)
    (backed : ∀ slot ∈ q.decl.locals, ∀ b dst, slot.byteLiteral = some b →
      literal b = some dst → rel dst (initialView #[] (.literal b)))
    (kept : ∀ c v dst, rel c v → copy c = some dst → rel dst (v.filter Value.isView)) :
    SlotRelation rel (locals copy literal blank q a) (entrySlots q s) := by
  apply SlotRelation.enter h q
  intro kind member
  have valid := List.all_eq_true.mp allowed kind member
  unfold initialLocal
  cases src : kind.byteSource with
  | none => exact vacant
  | some x =>
    simp only [src,Option.all_some] at valid
    obtain ⟨dst,hit⟩ := Option.isSome_iff_exists.mp valid
    change rel ((source copy literal a x).getD blank) (initialView s x)
    rw [hit]
    cases x with
    | literal lit => exact backed kind member lit dst (by simp [Slot.byteLiteral,src]) hit
    | input j =>
      rw [initialView,←CallInventory.value_eq_join]
      exact kept _ _ dst (h.slot j) hit

end Copies

/-- A view copied at entry does not duplicate its input token. -/
abbrev knownLocals := Copies.known Cell.capture? (fun _ => none)
abbrev withLocals := Copies.locals Cell.capture? (fun _ => none) .empty

theorem Realizes.enter (h : Realizes args a s) (valid : knownLocals q a) :
    Realizes args (withLocals q a) (entrySlots q s) := by
  apply Copies.enter Cell.capture? (fun _ => none) (blank := .empty) h valid rfl (by simp)
  intro c v dst held copy
  cases c <;> try contradiction
  case localSpan =>
    cases copy
    obtain ⟨_,rfl⟩ := held
    exact ⟨_,rfl⟩
  case words k home =>
    cases home <;> cases copy
    all_goals obtain ⟨same,_,rfl⟩ := held; exact ⟨same,_,rfl⟩
  case bytes k write n =>
    cases write <;> cases copy
    obtain ⟨x,root,live⟩ := held
    rw [live,root]
    exact ⟨x,x,root,rfl,.refl _⟩
  case alias =>
    cases copy
    obtain ⟨_,_,root,rfl,within⟩ := held
    exact ⟨_,_,root,rfl,within⟩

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
