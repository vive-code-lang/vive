-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy
import Vive.Analysis.Reachable

/-! Reference values and physical slot facts across ordinary calls. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check

/-- One resident in a directly held or borrowed collection. -/
def resident (storage : Value) (i : Nat) : Option Value :=
  match storage with
  | .record fields | .reference (.record fields) => fields[i]?
  | .buffer _ cells | .reference (.buffer _ cells) => cells[i]?
  | .slice cells lo hi => (cells.toSubarray lo hi)[i]?
  | .indexed _ cells | .reference (.indexed _ cells) => cells[i]?.join
  | _ => none

/-- A nonempty chain of successful field and resident projections.
    Reference represents a loan by its target value. -/
inductive Projection : Value → Value → Prop where
  | place (read : readPlace #[some parent] 0 path = .ok v) : Projection parent (.reference v)
  | cell (read : resident parent index = some v) : Projection parent (.reference v)
  | trans (outer : Projection parent mid) (inner : Projection mid child) : Projection parent child

theorem Projection.reference (h : Projection x y) : ∃ v, y = Value.reference v := by
  induction h with
  | place | cell => exact ⟨_, rfl⟩
  | trans _ _ _ inside => exact inside

/-- Facts are relative to the original entry arguments of the current activation. -/
private inductive Fact where
  | unknown | vacant | live | bytes
  | record (count : Nat)
  | input (position : Nat)
  | loan (root : Nat)
  deriving DecidableEq, Inhabited

private def Fact.present : Fact → Option Bool
  | .unknown => none | .vacant => some false | _ => some true

private def Fact.Holds (args : Slots) (v : Option Value) : Fact → Prop
  | .unknown => True
  | .vacant => v = none
  | .live => v.isSome = true
  | .bytes => ∃ view, v = some (.byteView view)
  | .record n => ∃ fields, v = some (.record fields) ∧ fields.length = n
  | .input j => v = args[j]! ∧ v.isSome = true
  | .loan j => ∃ root child, args[j]! = some root ∧ v = some child ∧ Projection root child

private theorem Fact.occupied {f : Fact} (seen : f.Holds args v) (known : f.present = some b) :
    v.isSome = b := by
  cases f <;> simp [Fact.Holds,Fact.present] at seen known
  all_goals subst b
  case vacant => simp [seen]
  case live => exact seen
  case bytes => obtain ⟨_,rfl⟩ := seen; rfl
  case record => obtain ⟨_,rfl,_⟩ := seen; rfl
  case input => exact seen.2
  case loan => obtain ⟨_,_,_,rfl,_⟩ := seen; rfl

private def Fact.borrow : Fact → Fact
  | .input j | .loan j => .loan j
  | _ => .live

private theorem Fact.project {f : Fact} (seen : f.Holds args (some parent)) (path : Projection parent child) :
    f.borrow.Holds args (some child) := by
  cases f <;> try rfl
  · exact ⟨parent, child, seen.1.symm, rfl, path⟩
  · obtain ⟨root,_,input,same,earlier⟩ := seen
    cases same
    exact ⟨root,child,input,rfl,earlier.trans path⟩

private abbrev Facts := Array Fact

private def Refines (a b : Facts) : Prop :=
  a.size = b.size ∧ ∀ j : Fin b.size, a[j.val]! = b[j.val]! ∨ b[j.val]! = .unknown ∨
    b[j.val]! = .live ∧ a[j.val]!.present = some true

private instance (a b : Facts) : Decidable (Refines a b) := by unfold Refines; infer_instance

private structure Matches (args : Slots) (facts : Facts) (s : Slots) : Prop where
  size : facts.size = s.size
  slot : ∀ i : Nat, facts[i]!.Holds args s[i]!

private theorem Matches.weaken (h : Matches args a s) (checked : Refines a b) : Matches args b s := by
  refine ⟨checked.1.symm.trans h.size, fun i => ?_⟩
  by_cases inside : i < b.size
  · rcases checked.2 ⟨i,inside⟩ with same | unknown | ⟨live,known⟩
    · exact same ▸ h.slot i
    · rw [unknown]; trivial
    · rw [live]; exact Fact.occupied (h.slot i) known
  · rw [getElem!_neg b i inside]; trivial

private theorem Matches.put (h : Matches args a s) (i : Nat) (observed : Fact.Holds args v f) :
    Matches args (a.set! i f) (s.set! i v) := by
  refine ⟨by simp [Array.set!_eq_setIfInBounds,h.size], fun j => ?_⟩
  have old := h.slot j
  simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds,h.size] at old ⊢
  split <;> try exact old
  split <;> first | exact observed | trivial

private theorem source_slot (read : liveAt s i = .ok v) : s[i]! = some v := by
  rw [CallInventory.value_eq_join]
  unfold liveAt at read
  split at read <;> cases read; assumption

private theorem place_read (read : readPlace s i path = .ok v) :
    ∃ root, s[i]! = some root ∧ Projection root (.reference v) := by
  obtain ⟨_,rootRead,fields⟩ := Result.bind_ok read
  obtain ⟨root,live,selected⟩ := Result.bind_ok rootRead
  refine ⟨root,source_slot live,.place (path := path) ?_⟩
  unfold readPlace
  rw [← fields]
  change ((do let parent ← liveAt #[some root] 0; _) >>= _) = _
  simp [liveAt,bind,Except.bind,selected]

private theorem resident_read (ran : runOp policy s mem (.borrowCell dst src index) = .ok out) :
    (out.ok = false ∧ out.slots = s) ∨
    ∃ root y, s[src]! = some root ∧ Projection root y ∧ out.ok = true ∧
      out.slots = s.set! dst (some y) := by
  obtain ⟨i,_,next⟩ := Result.bind_ok ran
  obtain ⟨root,read,done⟩ := Result.bind_ok next
  have selected : (match resident root i.toNat with
      | some v => Effect.mk true (s.set! dst (some (.reference v))) mem
      | _ => ⟨false,s,mem⟩) = out := by
    dsimp only at done
    split at done <;> try contradiction
    all_goals simp only [resident, bind, Except.bind, pure, Except.pure] at done ⊢
    all_goals split <;> simp_all only [Except.ok.injEq]
  cases atIndex : resident root i.toNat with
  | none => simp [atIndex] at selected; cases selected; exact .inl ⟨rfl,rfl⟩
  | some v =>
    simp [atIndex] at selected
    cases selected
    exact .inr ⟨root, .reference v, source_slot read, .cell atIndex, rfl, rfl⟩

private def clear (initial : Facts) (indices : List Nat) : Facts :=
  indices.foldl (fun f i => f.set! i .vacant) initial

private theorem Matches.clear (seen : Matches args a s) (xs : List Nat) :
    Matches args (clear a xs) (moveArgs s xs) := by
  induction xs generalizing a s with
  | nil => exact seen
  | cons x xs ih => exact ih (seen.put x (f := .vacant) rfl)

private def unpack (a : Facts) (dst : List Nat) :=
  dst.foldl (fun f i => f.set! i .live) a

private theorem Matches.unpack (seen : Matches args a s) (dst : List Nat) (fields : List Value)
    (arity : fields.length = dst.length) :
    Matches args (unpack a dst) ((dst.zip fields).foldl (fun frame (i,v) => frame.set! i (some v)) s) := by
  induction dst generalizing a s fields with
  | nil => exact seen
  | cons i dst ih =>
    cases fields with
    | nil => simp at arity
    | cons v vs => exact ih (seen.put i (f := .live) (v := some v) rfl) vs (by simpa using arity)

private structure Edges where
  yes : Facts
  no : Option Facts := none

private def primitive (a : Facts) : Op → Option Edges
  | .divmod q r .. => some ⟨(a.set! q .live).set! r .live,some a⟩
  | .inject dst _ fields => some { yes := (clear a fields).set! dst .live }
  | .openWindow w => some ⟨a.set! w.dst .bytes,some a⟩
  | .put buf elem => some ⟨(a.set! elem .vacant).set! buf .live,some a⟩
  | .init dst _ | .alloc dst _ | .store dst .. => some ⟨a.set! dst .live,some a⟩
  | .scalar dst op => some ⟨a.set! dst .live, if op matches .project .. | .copy _ | .wordOfOctet _ then none else some a⟩
  | .move src dst => some { yes := (a.set! src .vacant).set! dst a[src]! }
  | .drop i | .clear i => some { yes := a.set! i .vacant }
  | .cmp .. | .joinStart | .byteStore .. => some ⟨a,some a⟩
  | .load dst .. | .byteLoad dst .. => some ⟨a.set! dst .live,some a⟩
  | .countZeros _ dst _ | .set dst _ | .bin _ dst .. | .select _ dst .. | .len dst _ | .capacity dst _ | .slen dst _ | .scap dst _ =>
    some { yes := a.set! dst .live }
  | .pack dst fields => some { yes := (clear a fields).set! dst (.record fields.length) }
  | .unpack src fields =>
    if a[src]! = .record fields.length then some { yes := unpack (a.set! src .vacant) fields } else none
  | .stake table _ dst => some ⟨(a.set! table .live).set! dst .live,some a⟩
  | .endLoans xs => some { yes := clear a xs }
  | .borrow dst src _ => some { yes := a.set! dst a[src]!.borrow }
  | .borrowCell dst src _ => some ⟨a.set! dst a[src]!.borrow,some a⟩
  | _ => none

private def Edges.observed (args : Slots) (out : Effect) (edges : Edges) : Prop :=
  if out.ok then Matches args edges.yes out.slots
  else ∃ a, edges.no = some a ∧ Matches args a out.slots

private theorem packed_length {xs : List Nat} (read : xs.mapM (liveAt slots) = .ok items) :
    items.length = xs.length := by
  induction xs generalizing items with
  | nil => cases read; rfl
  | cons i xs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨_,_,rest⟩ := Result.bind_ok read
    obtain ⟨_,tail,done⟩ := Result.bind_ok rest
    cases done
    simp only [List.length_cons, ih tail]

private theorem primitive_sound (seen : Matches args a s)
    (ran : runOp policy s mem op = .ok out) (known : primitive a op = some edges) :
    edges.observed args out := by
  cases op <;> try cases known
  case load | byteLoad =>
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> cases done <;> first | exact ⟨_,rfl,seen⟩ | exact seen.put _ rfl
  case byteStore =>
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done
    · cases done; exact ⟨_,rfl,seen⟩
    · obtain ⟨_,_,last⟩ := Result.bind_ok done
      obtain ⟨_,_,finish⟩ := Result.bind_ok last
      cases finish; exact seen
  case unpack src fields =>
    simp only [primitive] at known
    split at known <;> cases known
    rename_i shape
    have arity := seen.slot src
    rw [shape] at arity
    obtain ⟨vs,stored,len⟩ := arity
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    cases Option.some.inj ((source_slot read).symm.trans stored)
    cases done
    exact (seen.put src (f := .vacant) rfl).unpack fields vs len
  case pack dst fields =>
    obtain ⟨vs,read,done⟩ := Result.bind_ok ran
    cases done
    exact (seen.clear fields).put dst (f := .record _) ⟨vs,rfl,packed_length read⟩
  case stake table idx dst =>
    obtain ⟨⟨n,cells⟩,_,step⟩ := Result.bind_ok ran
    obtain ⟨i,_,done⟩ := Result.bind_ok step
    dsimp only at done
    split at done <;> cases done
    · exact (seen.put table (f := .live) (v := some (.indexed (n-1) (cells.set! i.toNat none))) rfl).put dst rfl
    · exact ⟨_,rfl,seen⟩
  case select fn dst =>
    obtain ⟨_,_,step⟩ := Result.bind_ok ran
    obtain ⟨_,_,read⟩ := Result.bind_ok step
    obtain ⟨_,_,done⟩ := Result.bind_ok read
    cases done
    exact seen.put _ rfl
  case inject dst _ fields =>
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    cases done
    exact (seen.clear fields).put dst rfl
  case openWindow w =>
    obtain ⟨dst,_,_,_,_⟩ := w
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,more⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok more
    split at done <;> cases done
    · exact seen.put dst ⟨_,rfl⟩
    · exact ⟨_,rfl,seen⟩
  case init dst _ =>
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    dsimp only at done
    split at done <;> cases done
    · exact ⟨_,rfl,seen⟩
    · exact seen.put dst rfl
  case put buf elem =>
    obtain ⟨⟨cap,items⟩,_,step⟩ := Result.bind_ok ran
    dsimp only at step
    split at step
    · cases step
      exact ⟨_,rfl,seen⟩
    · obtain ⟨_,_,next⟩ := Result.bind_ok step
      obtain ⟨_,_,done⟩ := Result.bind_ok next
      cases done
      exact (seen.put elem (f := .vacant) rfl).put buf rfl
  case divmod q r _ _ =>
    obtain ⟨n,_,next⟩ := Result.bind_ok ran
    obtain ⟨d,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> cases done
    · exact ⟨_,rfl,seen⟩
    · exact (seen.put q (f := .live) (v := some (.word (n/d))) rfl).put r rfl
  case store dst _ _ =>
    obtain ⟨v,_,body⟩ := Result.bind_ok ran
    cases v <;> try cases body
    obtain ⟨_,_,read⟩ := Result.bind_ok body
    obtain ⟨_,_,done⟩ := Result.bind_ok read
    dsimp only at done
    split at done <;> cases done
    · exact ⟨_,rfl,seen⟩
    · exact seen.put dst rfl
  case alloc dst n =>
    obtain ⟨_,_,(⟨ok,slots⟩|⟨ok,id,slots⟩)⟩ := alloc_frame ran <;> simp only [Edges.observed,ok,slots]
    · exact ⟨_,rfl,seen⟩
    · exact seen.put dst rfl
  case scalar dst fn =>
    obtain ⟨v,result,done⟩ := Result.bind_ok ran
    cases v <;> cases done
    · cases fn <;> try exact ⟨_,rfl,seen⟩
      all_goals
        obtain ⟨x,_,bad⟩ := Result.bind_ok result
        first | cases bad | cases x <;> cases bad
    · exact seen.put dst rfl
  case joinStart =>
    cases ran
    unfold Edges.observed
    split
    · exact seen
    · exact ⟨_,rfl,seen⟩
  case cmp =>
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    cases done
    unfold Edges.observed
    split
    · exact seen
    · exact ⟨_,rfl,seen⟩
  case clear i => cases ran; exact seen.put i rfl
  case endLoans xs => cases ran; exact seen.clear xs
  case move src dst =>
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    cases done
    exact (seen.put src (f := .vacant) rfl).put dst ((source_slot read) ▸ seen.slot src)
  case drop i =>
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    cases done
    exact seen.put i rfl
  case borrow dst src path =>
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    obtain ⟨root,fromSlot,projected⟩ := place_read read
    cases done
    exact seen.put dst (Fact.project (fromSlot ▸ seen.slot src) projected)
  case borrowCell dst src index =>
    obtain ⟨ok,slots⟩ | ⟨root,child,fromSlot,projected,ok,slots⟩ := resident_read ran <;>
      simp only [Edges.observed,ok,slots]
    · exact ⟨_,rfl,seen⟩
    · exact seen.put dst (Fact.project (fromSlot ▸ seen.slot src) projected)
  case bin fn dst x y =>
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    cases done
    exact seen.put dst rfl
  all_goals
    obtain ⟨v,_,done⟩ := Result.bind_ok ran
    first | cases done; exact seen.put _ rfl | obtain ⟨_,_⟩ := v; cases done; exact seen.put _ rfl

private def gather {α : Type} [Inhabited α] (a : Array α) (xs : List Nat) : Array α :=
  (xs.map (fun i => a[i]!)).toArray

private theorem Matches.gathered (seen : Matches args a s) (xs : List Nat) :
    Matches args (gather a xs) (gather s xs) := by
  refine ⟨by simp [Composition.gather], fun j => ?_⟩
  simp only [Composition.gather,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    List.getElem?_toArray,List.getElem?_map]
  cases xs[j]? with
  | none => trivial
  | some i => simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using seen.slot i

private theorem Matches.views (seen : Matches args a s) (views : List (Nat × ByteView))
    (typed : ∀ i ∈ views.map Prod.fst, a[i]! = Fact.bytes) :
    Matches args a (restoreParents views s) := by
  induction views generalizing s with
  | nil => exact seen
  | cons v rest ih =>
    obtain ⟨i,view⟩ := v
    have byte := typed i List.mem_cons_self
    apply ih (s := s.set! i (some (.byteView view))) _ (fun j hit => typed j (.tail _ hit))
    refine ⟨by simp [Array.set!_eq_setIfInBounds,seen.size], fun j => ?_⟩
    by_cases same : i = j
    · subst j
      rw [byte]
      have inside : i < s.size := by
        rw [← seen.size]
        by_cases h : i < a.size
        · exact h
        · rw [getElem!_neg a i h] at byte; contradiction
      exact ⟨view,by simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,inside]⟩
    · simpa [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,same] using seen.slot j

private def Fact.subst (actuals : Facts) : Fact → Fact
  | .input j => actuals[j]!
  | .loan j => actuals[j]!.borrow
  | other => other

private theorem Fact.subst_holds (seen : Matches args actuals values)
    (returned : Fact.Holds values v f) : (f.subst actuals).Holds args v := by
  cases f <;> try exact returned
  case input j => rw [returned.1]; exact seen.slot j
  case loan j =>
    obtain ⟨root,child,read,rfl,path⟩ := returned
    exact Fact.project (read ▸ seen.slot j) path

/-- Read every substituted origin from the pre-call frame. Apply physical
    return writes in declaration order, even if actual arguments repeat. -/
private def resume (a : Facts) (xs : List Nat) (out : Facts) : Facts :=
  let input := gather a xs
  xs.zipIdx.foldl (fun f (i,j) => f.set! i (out[j]!.subst input)) (clear a xs)

private theorem Matches.resume (seen : Matches args a s) (xs : List Nat)
    (entered : Matches args (gather a xs) values) (done : Matches values out returned) :
    Matches args (resume a xs out) (restoreArgs (moveArgs s xs) xs returned) := by
  have applyWrites {f : Facts} {slots : Slots} (writes : List (Nat × Nat)) (before : Matches args f slots) :
      Matches args (writes.foldl (fun frame (i,j) => frame.set! i (out[j]!.subst (gather a xs))) f)
        (writes.foldl (fun frame (i,j) => frame.set! i returned[j]!) slots) := by
    induction writes generalizing f slots with
    | nil => exact before
    | cons pair tail ih =>
      obtain ⟨i,j⟩ := pair
      exact ih (before.put i (Fact.subst_holds entered (done.slot j)))
  exact applyWrites xs.zipIdx (seen.clear xs)

/-- Unpacking zips fields with destinations. Only the outer arity of a
    plain product is needed to prove that every destination is filled. -/
def productSize (records : List Record) : Ty → Option Nat
  | .array n _ => some n
  | .named name _ => do
    let r ← records.find? (·.name == name)
    if r.isHostOwned || r.isHostView || !r.cases.isEmpty then none else some r.fields.length
  | _ => none

structure Inputs (records : List Record) (d : Proc) (args : Slots) : Prop where
  arity : args.size = d.args.length
  present : ∀ (i : Nat) (slot : Slot), d.args[i]? = some slot → args[i]?.join.isSome = slot.live
  views : ∀ (i : Nat) (a : Slot), d.args[i]? = some a → a.live = true →
    a.ty.isByteView = true → ∃ v, args[i]! = some (.byteView v)
  products : ∀ (i : Nat) (a : Slot) n, d.args[i]? = some a → a.live = true →
    productSize records a.ty = some n → ∃ fields, args[i]! = some (.record fields) ∧ fields.length = n

theorem Inputs.bytes (h : Inputs records d args) : ByteInputs d args := by
  intro i slot found bytes live
  obtain ⟨v,hv⟩ := h.views i slot found live (by rw [bytes]; rfl)
  rw [CallInventory.value_eq_join] at hv
  cases val : args[i]? <;> simp_all

private def Fits (records : List Record) (d : Proc) (actuals : Facts) : Prop :=
  actuals.size = d.args.length ∧ ∀ i : Fin d.args.length,
    actuals[i.val]!.present = some d.args[i].live ∧
    (d.args[i].live = true → d.args[i].ty.isByteView = true → actuals[i.val]! = .bytes) ∧
    (d.args[i].live = true → ∀ n ∈ productSize records d.args[i].ty, actuals[i.val]! = .record n)

private instance (d : Proc) (a : Facts) : Decidable (Fits records d a) := by unfold Fits; infer_instance

private theorem Matches.inputs (seen : Matches args actuals values) (valid : Fits records d actuals) :
    Inputs records d values := by
  refine ⟨seen.size.symm.trans valid.1, ?_, ?_, ?_⟩
  · intro i slot atI
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp atI
    rw [← CallInventory.value_eq_join]
    exact Fact.occupied (seen.slot i) (valid.2 ⟨i,inside⟩).1
  · intro i slot atI live bytes
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp atI
    have item := seen.slot i
    rw [(valid.2 ⟨i,inside⟩).2.1 live bytes] at item
    exact item
  · intro i slot n atI live arity
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp atI
    have shape := (valid.2 ⟨i,inside⟩).2.2 live n arity
    have item := seen.slot i
    rw [shape] at item
    exact item

private def initial (records : List Record) (d : Proc) (s : Live) : Facts :=
  Array.ofFn fun i : Fin s.size => match s[i].present with
    | none => .unknown
    | some false => .vacant
    | some true => if i.val < d.args.length then
        if d.args[i.val]!.ty.isByteView then .bytes else (productSize records d.args[i.val]!.ty).elim (.input i) .record
      else .bytes

private theorem Matches.initial (inputs : Inputs records proc.decl args) (entered : Realizes live (entrySlots proc args)) :
    Matches args (initial records proc.decl live) (entrySlots proc args) := by
  refine ⟨by simp [Composition.initial,entered.size_eq], fun i => ?_⟩
  by_cases inside : i < live.size
  · rw [getElem!_pos (Composition.initial records proc.decl live) i (by simpa [Composition.initial] using inside)]
    simp only [Composition.initial,Array.getElem_ofFn,Fin.getElem_fin]
    have atSlot := entered.present i live[i] (getElem?_pos live i inside)
    rw [← CallInventory.value_eq_join] at atSlot
    cases known : live[i].present with
    | none => trivial
    | some b =>
      have occupied := atSlot b known
      cases b with
      | false => simpa [Fact.Holds] using occupied
      | true =>
        by_cases formal : i < proc.decl.args.length <;> simp only [formal,ite_true,ite_false]
        · have same : (entrySlots proc args)[i]! = args[i]! := by
            simp only [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_left (inputs.arity.symm ▸ formal)]
          rw [getElem!_pos proc.decl.args i formal]
          have found := getElem?_pos proc.decl.args i formal
          have live := inputs.present i _ found
          rw [← CallInventory.value_eq_join, ← same,occupied] at live
          split
          · rename_i bytes
            rw [same]
            exact inputs.views i _ found live.symm bytes
          · cases width : productSize records proc.decl.args[i].ty with
            | none => exact ⟨same,occupied⟩
            | some count =>
              rw [same]
              exact inputs.products i _ count found live.symm width
        · have past : args.size ≤ i := by rw [inputs.arity]; omega
          have within : i < (entrySlots proc args).size := entered.size_eq.symm ▸ inside
          have valid : i - args.size < proc.decl.locals.length := by
            simp only [entrySlots,Array.size_append,Array.size_map,List.size_toArray] at within
            omega
          let s := proc.decl.locals[i-args.size]
          have actual : (entrySlots proc args)[i]! = (s.byteSource.bind (initialView args)).map Value.byteView := by
            rw [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_right past,Array.getElem?_map,
              List.getElem?_toArray,getElem?_pos proc.decl.locals _ valid]
            rfl
          rw [actual] at occupied ⊢
          cases h : s.byteSource.bind (initialView args) with
          | none => simp [h] at occupied
          | some v => exact ⟨v,rfl⟩
  · rw [getElem!_neg (Composition.initial records proc.decl live) i (by simpa [Composition.initial] using inside)]
    trivial

/-- An initially live unscoped reference is returned unchanged. An exact
    reference result denotes a projection from its declared entry argument. -/
private def occupied (records : List Record) (slot : Slot) (i : Nat) (root : Option Nat) : Fact :=
  if slot.ty matches .ref _ then
    match root with
    | some j => .loan j
    | none => if slot.live then .input i else .live
  else if slot.ty.isByteView then .bytes
  else if (slot.ty matches .slice _) && slot.live && slot.origins.isNone then .input i
  else (productSize records slot.ty).elim .live .record

private theorem occupied_present (slot : Slot) (i : Nat) (root : Option Nat) :
    (occupied records slot i root).present = some true := by
  unfold occupied
  cases root <;> cases productSize records slot.ty <;>
    simp only [apply_ite Fact.present,Option.elim] <;> simp only [Fact.present,ite_self]

private def observed (records : List Record) (d : Proc) (s : Live) : Facts :=
  Array.ofFn fun i : Fin s.size => match s[i].present with
    | none => .unknown
    | some false => .vacant
    -- Reference origins in this proof refer to *entry arguments*. A
    -- temporary local still proves occupancy, without an invented input.
    | some true => occupied records (slotAt d i) i (s[i].origin?.filter (· < d.args.length))

private def result (records : List Record) (d : Proc) (ok : Bool) (i : Nat) (arg : Slot) : Fact :=
  if d.liveOnExit ok arg then occupied records arg i (arg.exactRoot?.bind fun name => (slotIndex d name).toOption)
  else .vacant

private def outputs (records : List Record) (d : Proc) (ok : Bool) : Facts :=
  Array.ofFn (fun i : Fin d.args.length => result records d ok i d.args[i]) ++
    d.locals.toArray.map (fun s => if s.canForget || s.byteSource.isSome then .unknown else .vacant)

structure Returned (d : Proc) (args : Slots) (ok : Bool) (slots : Slots) : Prop where
  size : slots.size = d.slots.length
  present : ∀ (i : Nat) (a : Slot), d.args[i]? = some a → slots[i]?.join.isSome = d.liveOnExit ok a
  vacant : ∀ (j : Nat) (s : Slot), d.locals[j]? = some s → s.canForget = false →
    s.byteSource.isSome = false → slots[d.args.length+j]?.join = none
  preserved : ∀ (i : Nat) (a : Slot) t, d.args[i]? = some a → a.ty = .ref t → a.origins = none →
    a.live = true → d.liveOnExit ok a = true → slots[i]?.join = args[i]?.join
  slice : ∀ (i : Nat) (a : Slot) t, d.args[i]? = some a → a.ty = .slice t → a.origins = none →
    a.live = true → d.liveOnExit ok a = true → slots[i]?.join = args[i]?.join
  origin : ∀ (i : Nat) (a : Slot) t name j, d.args[i]? = some a → a.ty = .ref t →
    a.exactRoot? = some name → slotIndex d name = .ok j → d.liveOnExit ok a = true →
    ∃ root target, args[j]?.join = some root ∧ slots[i]?.join = some (.reference target) ∧
      Projection root (.reference target)

private theorem Matches.returned (done : Matches args (outputs records d ok) slots) : Returned d args ok slots := by
  have formal (i : Nat) (a : Slot) (found : d.args[i]? = some a) :
      (result records d ok i a).Holds args slots[i]! := by
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp found
    have seen := done.slot i
    rw [getElem!_pos (outputs records d ok) i (by simp [outputs]; omega)] at seen
    simpa [outputs,inside] using seen
  constructor
  · simpa [outputs,Proc.slots] using done.size.symm
  · intro i a found
    rw [← CallInventory.value_eq_join]
    refine Fact.occupied (formal i a found) ?_
    cases live : d.liveOnExit ok a <;> simp [result,live,occupied_present]; rfl
  · intro j s found ordinary literal
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp found
    have seen := done.slot (d.args.length + j)
    rw [getElem!_pos (outputs records d ok) _ (by simp [outputs,inside])] at seen
    simpa [outputs,Nat.add_sub_cancel_left,eq,ordinary,literal,Fact.Holds,CallInventory.value_eq_join] using seen
  · intro i a t found refType noRoot live retained
    have seen := formal i a found
    simp only [result,occupied,refType,Slot.exactRoot?,noRoot,Option.bind_none,live,retained,if_true] at seen
    simpa only [CallInventory.value_eq_join] using seen.1
  · intro i a t found sliceType noRoot live retained
    have seen := formal i a found
    simp only [result,occupied,sliceType,Ty.isByteView,noRoot,live,retained] at seen
    simpa only [CallInventory.value_eq_join] using seen.1
  · intro i a t name j found refType named rootIndex retained
    have seen := formal i a found
    simp only [result,occupied,refType,named,Option.bind,rootIndex,Except.toOption,retained,if_true] at seen
    obtain ⟨root,child,source,output,path⟩ := seen
    obtain ⟨v,rfl⟩ := path.reference
    exact ⟨root,v,(CallInventory.value_eq_join args j).symm.trans source,
      (CallInventory.value_eq_join slots i).symm.trans output,path⟩

private theorem Matches.realizes (seen : Matches args (observed records d s) slots) : Realizes s slots := by
  refine ⟨by simpa [observed] using seen.size, ?_⟩
  intro i state found b known
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp found
  rw [← CallInventory.value_eq_join]
  refine Fact.occupied (seen.slot i) ?_
  rw [getElem!_pos (observed records d s) i (by simp [observed,inside])]
  cases b <;> simp [observed, known, occupied_present]; rfl

private def Windowed (records : List Record) (d : Proc) (ws : List CallWindow) (actuals : Facts) :=
  ∀ i ∈ ws.map (·.position), actuals[i]! = Fact.bytes ∧ ∀ ok : Bool, (outputs records d ok)[i]! = Fact.bytes

private instance (records d ws actuals) : Decidable (Windowed records d ws actuals) := by
  unfold Windowed; infer_instance

private inductive Step (program : Checked) (names : List String) (a yes no : Facts) : Op → Prop where
  | op (computed : primitive a op = some edges) (success : Refines edges.yes yes)
      (refusal : ∀ b ∈ edges.no, Refines b no) : Step program names a yes no op
  | call (covered : name ∈ names) (resolved : program.findProc? name = some callee)
      (inputs : Fits program.records callee.decl (gather a xs))
      (preflight : ws.isEmpty = false → Refines a no)
      (windows : Windowed program.records callee.decl ws (gather a xs))
      (restore : ∀ ok : Bool, .ret ok ∈ callee.code →
        Refines (resume a xs (outputs program.records callee.decl ok)) (if ok then yes else no)) :
      Step program names a yes no (.call name tys xs ws)

private def At (program : Checked) (names : List String) (d : Proc)
    (facts : Nat → Facts) (pc : Nat) : Instr → Prop
  | .jump dst => Refines (facts pc) (facts dst)
  | .step op yes no => Step program names (facts pc) (facts yes) (facts no) op
  | .ret ok => Refines (facts pc) (outputs program.records d ok)
  | .fault => True

private abbrev Rows := Array (Option Live)
private def state (rows : Rows) (i : Nat) : Live := rows[i]?.join.getD #[]
private def factsAt (records : List Record) (d : Proc) (rows : Rows) (i : Nat) := observed records d (state rows i)

private structure Body (source : Program) (program : Checked) (names : List String)
    (proc : CheckedProc) (rows : Rows) : Prop where
  flow : Check.flowStates source proc.decl proc.code program.withoutErr = .ok rows
  declared : Check.checkSlotDeclarations source proc.decl = .ok ()
  init : proc.decl.slots.toArray.mapM (Check.entrySlot proc.decl) = .ok (state rows 0)
  start : Refines (initial program.records proc.decl (state rows 0)) (factsAt program.records proc.decl rows 0)
  site : ∀ pc instr, proc.code[pc]? = some instr →
    (state rows pc).size = (state rows 0).size → At program names proc.decl (factsAt program.records proc.decl rows) pc instr

/-- The machine never changes activation size. An absent flow row cannot
    describe a reachable PC of a nonempty frame. -/
private theorem Body.lookup {start : Slots} (body : Body source program names proc rows)
    (entered : Matches args (factsAt program.records proc.decl rows 0) start)
    (path : History program policy proc start pc slots)
    (here : Matches args (factsAt program.records proc.decl rows pc) slots)
    (atPC : proc.code[pc]? = some instr) : At program names proc.decl (factsAt program.records proc.decl rows) pc instr :=
  body.site pc instr atPC (here.realizes.size_eq.trans (path.frame_size.trans entered.realizes.size_eq.symm))

private theorem Body.enter (body : Body source program names proc rows) (inputs : Inputs program.records proc.decl args) :
    Matches args (factsAt program.records proc.decl rows 0) (entrySlots proc args) :=
  (Matches.initial inputs
    (entry proc args body.init inputs.arity inputs.present inputs.bytes body.declared)).weaken body.start

private def Covered (source : Program) (program : Checked) (names : List String) (name : String) : Prop :=
  ∃ proc rows, program.findProc? name = some proc ∧ Body source program names proc rows

/-- Every included procedure has an inspected body and every call resolves
    inside the same set. A recursive call needs no induction on source depth. -/
structure Certificate (source : Program) (program : Checked) (name : String) where
  names : List String
  root : name ∈ names
  bodies : ∀ child ∈ names, Covered source program names child

private theorem Certificate.body (cert : Certificate source program entryName)
    (member : name ∈ cert.names) (resolved : program.findProc? name = some proc) :
    ∃ rows, Body source program cert.names proc rows := by
  obtain ⟨_,rows,found,body⟩ := cert.bodies name member
  cases Option.some.inj (found.symm.trans resolved)
  exact ⟨rows,body⟩

private theorem walk (cert : Certificate source program root)
    (path : History program policy proc start pc slots)
    (body : Body source program cert.names proc rows)
    (entered : Matches args (factsAt program.records proc.decl rows 0) start) :
    Matches args (factsAt program.records proc.decl rows pc) slots := by
  induction path generalizing rows args with
  | entry => exact entered
  | jump prior site ih =>
    have before := ih body entered
    exact before.weaken (body.lookup entered prior before site)
  | op prior site ran ih =>
    have before := ih body entered
    cases body.lookup entered prior before site with
    | call => cases ran
    | op computed success refusal =>
      have after := primitive_sound before ran computed
      unfold Edges.observed at after
      split at after <;> rename_i ok
      · simpa only [ok,if_true] using after.weaken success
      · obtain ⟨b,edge,seen⟩ := after
        simpa only [if_neg ok] using seen.weaken (refusal b edge)
  | windowRefused prior site _ ih =>
    have before := ih body entered
    cases body.lookup entered prior before site with
    | op computed => cases computed
    | call _ _ _ preflight _ _ => exact before.weaken (preflight rfl)
  | call prior site prepared found call exit ih inner =>
    have before := ih body entered
    cases body.lookup entered prior before site with
    | op computed => cases computed
    | call covered resolved fits _ windows restore =>
      rw [Checked.findProc?_eq,found] at resolved
      cases resolved
      obtain ⟨children,rfl,order,parents⟩ := prepare_views prepared
      obtain ⟨_,callee⟩ := cert.body covered (by simpa using found)
      have actual := (before.gathered _).views children (fun i hit => (windows i (order ▸ hit)).1)
      have initial := callee.enter (actual.inputs fits)
      have after := inner callee initial
      have result := after.weaken (callee.lookup initial call after exit)
      have published := result.views _ (fun i hit => (windows i (List.mem_reverse.mp (parents ▸ hit))).2 _)
      have resumed := (before.resume _ actual published).weaken (restore _ (Array.mem_of_getElem? exit))
      simpa only [apply_ite] using resumed

/-- At every visited PC of the certified entry frame, including ordinary
    returns from nested calls, the physical slots realize the flow analysis. -/
theorem history (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (path : History program policy proc (entrySlots proc args) pc slots) :
    ∃ rows, Check.flowStates source proc.decl proc.code program.withoutErr = .ok rows ∧
      Realizes (rows[pc]?.join.getD #[]) slots := by
  obtain ⟨rows,body⟩ := cert.body cert.root resolved
  exact ⟨rows,body.flow,(walk cert path body (body.enter inputs)).realizes⟩

private theorem savedEntry (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (saved : SavedPath program policy proc (entrySlots proc args) child start stack) :
    ∃ values rows, Body source program cert.names child rows ∧ Matches values (factsAt program.records child.decl rows 0) start := by
  induction saved with
  | root =>
    obtain ⟨_,body⟩ := cert.body cert.root resolved
    exact ⟨_,_,body,body.enter inputs⟩
  | push _ prior site prepared found ih =>
    obtain ⟨_,_,body,entry⟩ := ih
    have seen := walk cert prior body entry
    cases body.lookup entry prior seen site with
    | op computed => cases computed
    | call covered resolved fits _ windows _ =>
      rw [Checked.findProc?_eq,found] at resolved
      cases resolved
      obtain ⟨children,rfl,order,_⟩ := prepare_views prepared
      obtain ⟨_,callee⟩ := cert.body covered (by simpa using found)
      have actual := (seen.gathered _).views children (fun i hit => (windows i (order ▸ hit)).1)
      exact ⟨_,_,callee,callee.enter (actual.inputs fits)⟩

/-- The current frame may belong to an ordinary helper. Its physical
    arguments are derived from the original caller and intervening calls. -/
theorem current (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (active : Current program policy proc (entrySlots proc args) frame stack) :
    ∃ rows, Check.flowStates source frame.proc.decl frame.proc.code program.withoutErr = .ok rows ∧
      Realizes (rows[frame.pc]?.join.getD #[]) frame.slots := by
  obtain ⟨_,saved,path⟩ := active
  obtain ⟨_,_,body,start⟩ := savedEntry cert resolved inputs saved
  exact ⟨_,body.flow,(walk cert path body start).realizes⟩

theorem atReturn (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (path : History program policy proc (entrySlots proc args) pc slots) (site : proc.code[pc]? = some (.ret ok)) :
    Returned proc.decl args ok slots := by
  obtain ⟨rows,body⟩ := cert.body cert.root resolved
  have start := body.enter inputs
  have reached := walk cert path body start
  exact (reached.weaken (body.lookup start path reached site)).returned

/-- Any ordinary return of the actual fuel-bounded machine obeys the
    declared occupancy and reference origins, on the exit actually taken. -/
theorem returned (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (ran : Machine.exec program policy fuel (Machine.frame proc args) [] mem = .ok (.returned ok slots,final)) :
    Returned proc.decl args ok slots := by
  obtain ⟨_,path,site⟩ := history_of_exec ran
  exact atReturn cert resolved inputs path site

structure Failure where
  procedure : String
  pc : Option Nat
  reason : String
  deriving Repr

private def checkEach {P : α → Prop} (xs : List α)
    (check : (x : α) → Except Failure (PLift (P x))) : Except Failure (PLift (∀ x ∈ xs, P x)) := do
  match xs with
  | [] => return ⟨by simp⟩
  | x :: rest =>
    let head ← check x
    let tail ← checkEach rest check
    return ⟨List.forall_mem_cons.mpr ⟨head.down,tail.down⟩⟩

private def returns (proc : CheckedProc) (ok : Bool) :=
  proc.code.any fun | .ret b => b == ok | _ => false

private theorem can_return (hit : .ret ok ∈ proc.code) : returns proc ok = true :=
  Array.any_eq_true'.mpr ⟨_, hit, by simp⟩

private def checkStep (program : Checked) (names : List String) (a yes no : Facts)
    (op : Op) : Result (PLift (Step program names a yes no op)) := do
  match op with
  | .call name _ xs ws =>
    if member : name ∈ names then
      match found : program.findProc? name with
      | none => throw s!"unknown callee '{name}'"
      | some callee =>
        if fits : Fits program.records callee.decl (gather a xs) then
          if preflight : ws.isEmpty = false → Refines a no then
            if windows : Windowed program.records callee.decl ws (gather a xs) then
              if restored : ∀ ok : Bool, returns callee ok = true →
                  Refines (resume a xs (outputs program.records callee.decl ok)) (if ok then yes else no) then
                return ⟨.call member found fits preflight windows (fun ok hit => restored ok (can_return hit))⟩
              throw s!"return from '{name}' does not establish the caller's frame"
            throw s!"window passed to '{name}' lacks a retained descriptor"
          throw s!"window refusal before '{name}' does not establish the caller's frame"
        throw s!"arguments to '{name}' have unproved occupancy, byte descriptor or product shape"
    throw s!"callee '{name}' is outside the inspected graph"
  | other =>
    match computed : primitive a other with
    | none => throw "unsupported primitive"
    | some edges =>
      if good : Refines edges.yes yes then
        if bad : ∀ b ∈ edges.no, Refines b no then return ⟨.op computed good bad⟩
        throw "refusal does not establish the successor frame"
      throw "success does not establish the successor frame"

private def checkAt (program : Checked) (names : List String) (d : Proc)
    (facts : Nat → Facts) (pc : Nat) (instr : Instr) :
    Result (PLift (At program names d facts pc instr)) := do
  match instr with
  | .step op yes no => checkStep program names (facts pc) (facts yes) (facts no) op
  | .ret ok =>
    if valid : Refines (facts pc) (outputs program.records d ok) then return ⟨valid⟩
    throw "return does not establish the declared occupancy or reference origin"
  | .jump dst =>
    if valid : Refines (facts pc) (facts dst) then return ⟨valid⟩
    throw "jump does not establish the successor frame"
  | .fault => return ⟨True.intro⟩

private def checkBody (source : Program) (program : Checked) (total : Std.HashSet String)
    (admitted : total = program.withoutErr) (names : List String) (name : String) :
    Except Failure (PLift (Covered source program names name)) := do
  let fail := Failure.mk name none
  match found : program.findProc? name with
  | none => throw (fail "missing procedure")
  | some proc =>
    if proc.decl.nativeLeaf.isSome || proc.decl.isMethod || (program.methods.lookup name).isSome then
      throw (fail "foreign or dispatched body")
    match declared : Check.checkSlotDeclarations source proc.decl with
    | .error e => throw (fail e)
    | .ok () =>
    match flow : Check.flowStates source proc.decl proc.code total with
    | .error e => throw (fail e)
    | .ok rows =>
    match init : proc.decl.slots.toArray.mapM (Check.entrySlot proc.decl) with
    | .error e => throw (fail e)
    | .ok first =>
    if same : first = state rows 0 then
      let facts := factsAt program.records proc.decl rows
      if start : Refines (initial program.records proc.decl (state rows 0)) (facts 0) then
        let sites ← checkEach (List.finRange proc.code.size)
          (P := fun pc : Fin proc.code.size => (state rows pc).size = (state rows 0).size → At program names proc.decl facts pc proc.code[pc])
          fun pc => do
            if reachable : (state rows pc).size = (state rows 0).size then
              let site ← (checkAt program names proc.decl facts pc proc.code[pc]).mapError (Failure.mk name (some pc))
              return ⟨fun _ => site.down⟩
            else return ⟨fun same => (reachable same).elim⟩
        return ⟨⟨proc,rows,found,admitted ▸ flow,declared,same ▸ init,start,by
          intro pc instr atPC
          obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp atPC
          exact sites.down ⟨pc,inside⟩ (List.mem_ofFn.mpr ⟨_,rfl⟩)⟩⟩
      throw (fail "entry requires an origin beyond argument occupancy")
    throw (fail "flow entry differs from the incoming frame")

/-- Only the called bodies need to be in the fragment. Resolve direct calls
    as the Reference machine does, leaving other exports unexamined. -/
def certify (source : Program) (program : Checked) (name : String) :
    Except Failure (Certificate source program name) := do
  let children := fun target => do
    let proc ← Machine.findProc program target
    return proc.code.toList.filterMap fun | .step (.call n ..) .. => some n | _ => none
  match walk : Analysis.Reachable.reachableFromRoots [name] children with
  | .error e => throw ⟨name,none,e⟩
  | .ok names =>
    let all ← checkEach names (checkBody source program program.withoutErr rfl names)
    have included := (Analysis.Reachable.reachableFromRoots_exact walk).2.1 name
    return ⟨names,included.mpr (.root (by simp)),all.down⟩

end Vive.Core.Reference.FrameOccupancy.Composition
