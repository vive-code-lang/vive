-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Monadic
import Vive.Core.Result.Bind
import Vive.Core.Span
import Vive.Core.Reference.Primitive.Words
import Vive.Core.Reference.Interleaving.Scalars
import Vive.Core.Reference.Refusal
import Vive.Core.Reference.Interleaving.CallTree.Serial
import Vive.Core.Reference.Interleaving.ObjectCells

namespace Vive.Core.Reference.Interleaving
open scoped Vive.Core.Result

/-- Length applies to all three kinds. Each load needs its own kind. -/
inductive Sequence where
  | words | bytes (width : Nat) | slice
  deriving DecidableEq

/-- The caller tracks input origins and the worker tracks unique holders.
    They share the rules for data, sequences and projected byte windows. -/
structure DataSlots (α : Type) where
  empty : α
  value : Entry.Data → α
  ref : Entry.Data → α
  data? : α → Option Entry.Data
  present : α → Bool
  select : α → List Nat → Option Entry.Data
  discard : α → Bool
  whole? : α → Option α
  span : α
  subslice : α → α
  item : α → α
  sequence? : α → Option Sequence
  field : α → Op → Nat → α

namespace DataSlots
def Residents (rel : α → Option Value → Prop) (item : α) (xs : Subarray Value) :=
  ∀ (index : Nat) v, xs[index]? = some v → rel item (some (.reference v))

private theorem Residents.project {item : α} (all : Residents rel item xs) (cut : Span.project xs lo n = some child) :
    Residents rel item (child.array.toSubarray child.start child.stop) := by
  intro i x at_
  rw [Span.restore_endpoints,Span.read_project cut] at at_
  split at at_ <;> first | exact all _ _ at_ | contradiction

variable {α : Type} [Inhabited α] (k : DataSlots α)

def projected (c : α) (via : Bool) (path : List Nat) : Option Entry.Data :=
  if via then k.select c path else (k.data? c).bind (·.field path)

def scalar? (c : α) : Option Scalar :=
  match k.data? c with
  | some (.scalar t) => some t
  | _ => none
def word (a : Array α) (x : Arg) := Scalar.operand (fun i => k.scalar? a[i]!) x = some .word
instance (a x) : Decidable (k.word a x) := by unfold word; infer_instance
def clear (a : Array α) (ids : List Nat) := ids.foldl (fun row i => row.set! i k.empty) a
@[inline] def unpack (a : Array α) (dst : List Nat) (ds : List Entry.Data) (borrowed := false) :=
  let put := if borrowed then k.ref else k.value
  Id.run (Analysis.Indexed.foldPairsM dst ds a fun row _ i d => row.set! i (put d))

def BuildsSlice (rel : α → Option Value → Prop) (elem : α) :=
  ∀ xs lo hi, Residents rel elem (xs.toSubarray lo hi) → rel (k.subslice elem) (some (.slice xs lo hi))

def Contents (rel : α → Option Value → Prop) (c : α) : Sequence → Option Value → Prop
  | .words, v => (∃ xs, v = some (.span xs)) ∨ (∃ id xs, v = some (.owner id xs))
  | .bytes _, v => ∃ x, v = some (.byteView x)
  | .slice, v =>
    ∃ xs lo hi, v = some (.slice xs lo hi) ∧ Residents rel (k.item c) (xs.toSubarray lo hi) ∧ k.BuildsSlice rel (k.item c)

structure Models (rel : α → Option Value → Prop) : Prop where
  vacant : rel k.empty none
  write : ∀ {d x}, d.accepts x → rel (k.value d) (some x)
  borrow : ∀ {d x}, d.accepts x → rel (k.ref d) (some (.reference x))
  read : ∀ {c v d}, rel c v → k.data? c = some d → ∃ x, v = some x ∧ d.accepts x
  discard : ∀ {c v m}, rel c v → k.discard c → ∃ x, v = some x ∧ Reference.release x m = m
  whole : ∀ {c v d}, rel c v → k.whole? c = some d → (k.sequence? c).isSome ∧ rel d v
  array : ∀ d, k.BuildsSlice rel (k.ref d)
  span : ∀ xs, rel k.span (some (.span xs))
  sequence : ∀ {c v t}, rel c v → k.sequence? c = some t → k.Contents rel c t v
  field : ∀ {c parent child width n op}, rel c (some (.byteView parent)) → k.sequence? c = some (.bytes width) →
    ByteOrigin.Within (extent width parent) (extent n child) → (Coordinate.ofOp op).valid parent.start (extent n child) →
    rel (k.field c op n) (some (.byteView child))
  target : ∀ {c v path t}, rel c v → k.select c path = some t →
    ∃ x, v = some (.reference x) ∧ t.shaped path.reverse x
  occupied : ∀ {c v}, rel c v → v.isSome = k.present c

/-- Success transforms the row. A possible refusal retains it. -/
structure Rule (a : Array α) (op : Op) where
  next : Array α
  mayRefuse : Bool
  serial : CallTree.serial op
  sound : ∀ {rel policy s mem}, k.Models rel → SlotRelation rel a s →
    (∃ out, runOp policy s mem op = .ok ⟨true,out,mem⟩ ∧ SlotRelation rel next out) ∨
    (mayRefuse = true ∧ runOp policy s mem op = .ok ⟨false,s,mem⟩)

variable {k : DataSlots α} {rel : α → Option Value → Prop} {a : Array α} {s : Slots}

theorem Models.words (m : k.Models rel) (h : SlotRelation rel a s) (kind : k.sequence? a[i]! = some .words) :
    ∃ xs, readWords s i = .ok xs := by
  rcases m.sequence (h.slot i) kind with ⟨xs,hx⟩ | ⟨_,xs,hx⟩
  · exact ⟨xs,by simp [readWords,liveAt_iff.mpr hx]⟩
  · exact ⟨xs.toSubarray,by simp [readWords,liveAt_iff.mpr hx]⟩

theorem Models.descriptor {i : Nat} (m : k.Models rel) (h : SlotRelation rel a s) (kind : (k.sequence? a[i]!).isSome) :
    ∃ v : Value, s[i]! = some v ∧ v.whole = v ∧ ∃ n, readLength s i = .ok n := by
  obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp kind
  have held := m.sequence (h.slot i) hit
  cases t with
  | words => rcases held with ⟨xs,seen⟩ | ⟨_,xs,seen⟩ <;> exact ⟨_,seen,rfl,xs.size,by rw [readLength,liveAt_iff.mpr seen]; rfl⟩
  | bytes => obtain ⟨v,seen⟩ := held; exact ⟨_,seen,rfl,v.length,by rw [readLength,liveAt_iff.mpr seen]; rfl⟩
  | slice => obtain ⟨_,lo,hi,seen,_⟩ := held; exact ⟨_,seen,rfl,hi-lo,by rw [readLength,liveAt_iff.mpr seen]; rfl⟩

theorem Models.scalars (m : k.Models rel) (h : SlotRelation rel a s) :
    Scalar.Readable (fun i => k.scalar? a[i]!) s := by
  intro i t found
  dsimp only [scalar?] at found
  split at found <;> cases found
  rename_i kind
  obtain ⟨v,hv,typed⟩ := m.read (h.slot i) kind
  cases typed with
  | scalar held => exact ⟨v,liveAt_iff.mpr hv,held⟩
  | fields shape => contradiction

private theorem Models.projection (m : k.Models rel) (h : SlotRelation rel a s)
    (kind : k.projected a[i]! via path = some t) :
    ∃ v, readPlace s i ⟨via,path⟩ = .ok v ∧ t.accepts v := by
  cases via with
  | true =>
    obtain ⟨_,loc,shape⟩ := m.target (h.slot i) kind
    rw [Entry.target true path (liveAt_iff.mpr loc)]
    exact shape
  | false =>
    obtain ⟨_,data,hit⟩ := Option.bind_eq_some.mp kind
    obtain ⟨_,loc,valid⟩ := m.read (h.slot i) data
    rw [Entry.target false path (liveAt_iff.mpr loc)]
    exact Entry.Data.project valid hit

/-- A literal array and a loaded array have the same repeated member. -/
private def packed (rs : List Record) (ty : Ty) (ds : List Entry.Data) :
    {d : Entry.Data // d.parts = some ds} :=
  let product := ⟨.product ds,rfl⟩
  match ty with
  | .array n elem =>
    match ds.head? <|> Entry.Data.ofType rs elem with
    | some first =>
      if same : ds.length = n ∧ ∀ t ∈ ds, t = first then
        ⟨.array n first,congrArg some (List.eq_replicate_iff.mpr same).symm⟩
      else product
    | none => product
  | _ => product

private theorem array_members :
    Entry.Data.accepts (.array n d) v ↔ ∃ xs, v = .record xs ∧ xs.length = n ∧ ∀ x ∈ xs, d.accepts x := by
  have rows (xs : List Value) : Entry.Members (List.replicate n d) xs ↔ xs.length = n ∧ ∀ x ∈ xs, d.accepts x := by
    induction xs generalizing n with
    | nil => simp [Entry.Members]
    | cons x xs ih =>
      cases n with
      | zero => simp [Entry.Members]
      | succ n => simp [List.replicate_succ,Entry.Members.cons,ih,and_left_comm]
  rw [Entry.Data.accepts_parts (d := .array n d) rfl]
  simp only [rows]

private def contents? (k : DataSlots α) (c : α) := k.data? c <|> k.select c []

private theorem Models.contents (m : k.Models rel) (h : SlotRelation rel a s) (pick : k.contents? a[i]! = some d) :
    ∃ x, (liveAt s i = .ok x ∨ liveAt s i = .ok (.reference x)) ∧ d.accepts x := by
  cases here : k.data? a[i]! <;> simp [contents?,here] at pick
  · obtain ⟨x,loc,_,eq,valid⟩ := m.target (h.slot i) pick
    cases eq
    exact ⟨x,.inr (liveAt_iff.mpr loc),valid⟩
  · cases pick
    obtain ⟨v,loc,ok⟩ := m.read (h.slot i) here
    exact ⟨v,.inl (liveAt_iff.mpr loc),ok⟩

private def element? (k : DataSlots α) (src : α) : Option α :=
  match k.contents? src with
  | some (.array _ d) => some (k.ref d)
  | _ => if k.sequence? src = some .slice then some (k.item src) else none

private inductive Storage (s : Slots) (i : Nat) : Subarray Value → Prop where
  | fixed (read : liveAt s i = .ok (.record xs)) : Storage s i xs.toArray.toSubarray
  | borrowed (read : liveAt s i = .ok (.reference (.record xs))) : Storage s i xs.toArray.toSubarray
  | slice (read : liveAt s i = .ok (.slice xs lo hi)) : Storage s i (xs.toSubarray lo hi)

private theorem dense (xs : List Value) (i : Nat) : (xs.toArray.toSubarray)[i]? = xs[i]? := by
  simp [Array.toSubarray,Subarray.size,getElem?_def]
  split
  · change some (xs.toArray[0+i]'(by simp;omega)) = some xs[i]
    simp
  · rfl

private theorem Models.storage (m : k.Models rel) (h : SlotRelation rel a s)
    (pick : k.element? a[i]! = some elem) :
    ∃ xs, Storage s i xs ∧ Residents rel elem xs ∧ k.BuildsSlice rel elem := by
  unfold element? at pick
  split at pick
  · cases pick
    obtain ⟨_,loc,ok⟩ := m.contents h ‹_›
    obtain ⟨xs,rfl,_,each⟩ := array_members.mp ok
    refine ⟨_,loc.elim Storage.fixed Storage.borrowed,?_,m.array _⟩
    intro j x hit
    rw [dense] at hit
    exact m.borrow (each x (List.mem_of_getElem? hit))
  split at pick <;> cases pick
  obtain ⟨_,_,_,loc,each,wrap⟩ := m.sequence (h.slot i) (t := .slice) ‹_›
  exact ⟨_,.slice (liveAt_iff.mpr loc),each,wrap⟩

private theorem Models.unpack (m : k.Models rel) (h : SlotRelation rel a s)
    (values : Entry.Members ds vs) (dst : List Nat) (borrowed := false) :
    SlotRelation rel (k.unpack a dst ds borrowed)
      ((dst.zip vs).foldl (fun slots (i,x) => slots.set! i (some (if borrowed then .reference x else x))) s) := by
  simp [DataSlots.unpack,Analysis.Indexed.foldPairsM_unindexed,Id.run]
  cases borrowed
  · exact h.unpack dst values.1.symm fun d x hit => m.write (values.2 (d,x) hit)
  · exact h.unpack dst values.1.symm fun d x hit => m.borrow (values.2 (d,x) hit)

@[inline] private def putWord (k : DataSlots α) (a : Array α) (i : Nat) :=
  a.set! i (k.value (.scalar .word))

private theorem Models.putWord (m : k.Models rel) (h : SlotRelation rel a s) (i : Nat) (v : UInt64) :
    SlotRelation rel (k.putWord a i) (s.set! i (some (.word v))) :=
  h.put i (m.write (d := .scalar .word) (x := .word v) (.scalar True.intro))

private def project? (k : DataSlots α) (a : Array α)
    (proj : Projection (k.word a) op d i parent child) : Option (k.Rule a op) :=
  match kind : k.sequence? a[i]! with
  | some (.bytes width) =>
    if ok : max 1 width = parent ∧ 1 ≤ child then
      some ⟨a.set! d (k.field a[i]! op child),true,by cases proj <;> rfl,fun {_ policy _ mem} m h => by
        obtain ⟨_,live⟩ := m.sequence (h.slot i) kind
        rcases proj.run (policy := policy) (m := mem) (m.scalars h).word ok.1 ok.2 (readByteView_iff.mpr live) with
          refused | ⟨_,done,inside,where_⟩
        · exact .inr ⟨rfl,refused⟩
        exact .inl ⟨_,done,h.put d (m.field (live ▸ h.slot i) kind inside where_)⟩⟩
    else none
  | _ => none

private def assembled (tag : Option Nat) (vs : List Value) : Value :=
  .record (tag.elim vs fun n => .word n.toUInt64 :: vs)

/-- A packed array can infer its repeated element from the supplied
    fields. A variant selects a payload of the declared sum type. -/
private def packedShape? (rs : List Record) (ty : Ty) (ds : List Entry.Data) :
    (tag : Option Nat) → Option {d : Entry.Data // ∀ vs, Entry.Members ds vs → d.accepts (assembled tag vs)}
  | none =>
    let item := packed rs ty ds
    some ⟨item.val,fun vs valid => (Entry.Data.accepts_parts item.property).mpr ⟨vs,rfl,valid⟩⟩
  | some n =>
    match Entry.Data.ofType rs ty with
    | some (.choice arms) =>
      if hit : arms[n.toUInt64.toNat]? = some (.product ds) then
        some ⟨.choice arms,fun vs valid => .tag hit ((Entry.Data.accepts_parts rfl).mpr ⟨vs,rfl,valid⟩)⟩
      else none
    | _ =>
      -- The selected fields can be plain even when another arm carries
      -- an owner. Only its physical tag and fields are known here.
      some ⟨.product (.scalar .word :: ds),fun _ valid =>
        (Entry.Data.accepts_parts rfl).mpr ⟨_,rfl,Entry.Members.cons.mpr ⟨.scalar (k := .word) trivial,valid⟩⟩⟩

@[inline] private def pack? (k : DataSlots α) (p : Checked) (q : CheckedProc) (a : Array α)
    (d : Nat) (xs : List Nat) (tag : Option Nat) :
    Option (k.Rule a (tag.elim (.pack d xs) (fun t => .inject d t xs))) :=
  match fields : xs.mapM (fun i => k.data? a[i]!) with
  | some ds => do
    let item ← packedShape? p.records (Check.slotAt q.decl d).ty ds tag
    return ⟨(k.clear a xs).set! d (k.value item.val),false,by cases tag <;> rfl,fun m h => by
      obtain ⟨vs,loc,typed⟩ := Entry.Data.collect fields (fun i _ found => by
        obtain ⟨v,hit,valid⟩ := m.read (h.slot i) found
        exact ⟨v,liveAt_iff.mpr hit,valid⟩)
      have data := item.property vs typed
      cases tag <;> exact .inl ⟨_,by simp [runOp,loc] <;> rfl,(h.clear _ _ _ m.vacant).put _ (m.write data)⟩⟩
  | none => none

private theorem Models.variant (m : k.Models rel) (h : SlotRelation rel a s)
    (kind : k.projected a[i]! borrowed [] = some (.choice arms)) :
    ∃ (t : Nat) (vs : List Value) (arm : Entry.Data),
      variantAt s i borrowed = .ok (t,vs) ∧ arms[t]? = some arm ∧ arm.accepts (.record vs) := by
  obtain ⟨_,loc,valid⟩ := m.projection h kind
  cases valid with
  | fields shape => contradiction
  | @tag d vs t _ active payload =>
    refine ⟨_,_,_,?_,active,payload⟩
    obtain ⟨_,here,val⟩ := Result.bind_ok loc
    cases val
    obtain ⟨v,src,hit⟩ := Result.bind_ok here
    cases borrowed
    · cases hit
      simp [variantAt,src] <;> rfl
    · cases v <;> cases hit
      simp [variantAt,src] <;> rfl

@[inline] def rule? (k : DataSlots α) (p : Checked) (q : CheckedProc) (a : Array α) :
    (op : Op) → Option (k.Rule a op)
  | .equalViews d i j =>
    if pair : (k.sequence? a[i]! = some (.bytes 1) ∧ k.sequence? a[j]! = some (.bytes 1)) ∨
        (k.sequence? a[i]! = some .slice ∧ k.sequence? a[j]! = some .slice) then
      some ⟨k.putWord a d,false,rfl,fun {_ _ slots mem} m h => by
        have compared : ∃ b, equalViewValues slots mem i j = .ok b := by
          rcases pair with ⟨l,r⟩ | ⟨l,r⟩
          · obtain ⟨_,x⟩ := m.sequence (h.slot i) l
            obtain ⟨_,y⟩ := m.sequence (h.slot j) r
            simp [equalViewValues,liveAt_iff.mpr x,readByteView_iff.mpr y]
          · obtain ⟨_,_,_,x,_⟩ := m.sequence (h.slot i) l
            obtain ⟨_,_,_,y,_⟩ := m.sequence (h.slot j) r
            simp [equalViewValues,readSlice,liveAt_iff.mpr x,liveAt_iff.mpr y]
        obtain ⟨b,seen⟩ := compared
        exact .inl ⟨_,by simp [runOp,seen] <;> rfl,m.putWord h d (if b then 1 else 0)⟩⟩
    else none
  | .len d i =>
    if kind : (k.sequence? a[i]!).isSome then
      some ⟨k.putWord a d,false,rfl,fun m h => by
        obtain ⟨_,_,_,n,seen⟩ := m.descriptor h kind
        exact .inl ⟨_,by simp [runOp,seen] <;> rfl,m.putWord h _ n.toUInt64⟩⟩
    else match kind : k.contents? a[i]! with
      | some (.array n _) =>
        some ⟨k.putWord a d,false,rfl,fun m h => by
          obtain ⟨_,loc,ok⟩ := m.contents h kind
          obtain ⟨xs,rfl,size,_⟩ := array_members.mp ok
          exact .inl ⟨_,by rcases loc with loc | loc <;> simp [runOp,readLength,loc,size] <;> rfl,m.putWord h _ n.toUInt64⟩⟩
      | _ => none
  | .borrowCell d i x => match kind : k.element? a[i]! with
    | some elem =>
      if idx : k.word a x then
        some ⟨a.set! d elem,true,rfl,fun m h => by
          obtain ⟨xs,loc,each,_⟩ := m.storage h kind
          obtain ⟨j,read⟩ := (m.scalars h).word idx
          cases hit : xs[j.toNat]? with
          | none =>
            refine .inr ⟨rfl,?_⟩
            cases loc <;> rename_i live <;> simp [runOp,live,read,←dense,hit]
          | some y =>
            refine .inl ⟨_,?_,h.put _ (each _ _ hit)⟩
            cases loc <;> rename_i live <;> simp [runOp,live,read,←dense,hit]⟩
      else none
    | none => none
  | .openSpan d i x y =>
    if args : k.sequence? a[i]! = some .words ∧ k.word a x ∧ k.word a y then
      some ⟨a.set! d k.span,true,rfl,fun m h => by
        obtain ⟨xs,seen⟩ := m.words h args.1
        obtain ⟨offset,first⟩ := (m.scalars h).word args.2.1
        obtain ⟨n,size⟩ := (m.scalars h).word args.2.2
        cases cut : Span.project xs offset.toNat n.toNat
        · exact .inr ⟨rfl,by simp [runOp,seen,first,size,cut]⟩
        · exact .inl ⟨_,by simp [runOp,seen,first,size,cut] <;> rfl,h.put d (m.span _)⟩⟩
    else none
  | .openSlice d i x y => match kind : k.element? a[i]! with
    | some elem =>
      if args : k.word a x ∧ k.word a y then
        some ⟨a.set! d (k.subslice elem),true,rfl,fun m h => by
          obtain ⟨xs,loc,valid,wrap⟩ := m.storage h kind
          obtain ⟨offset,first⟩ := (m.scalars h).word args.1
          obtain ⟨n,size⟩ := (m.scalars h).word args.2
          cases cut : Span.project xs offset.toNat n.toNat
          · refine .inr ⟨rfl,?_⟩
            cases loc <;> rename_i live <;> simp [runOp,live,first,size,cut]
          · refine .inl ⟨_,?_,h.put d (wrap _ _ _ (valid.project cut))⟩
            cases loc <;> rename_i live <;> simp [runOp,live,first,size,cut]⟩
      else none
    | none => none
  | .exchange i x j => match kind : k.data? a[i]! with
    | some (.array n t) =>
      if args : k.word a x ∧ k.data? a[j]! = some t then
        some ⟨(a.set! i (k.value (.array n t))).set! j (k.value t),true,rfl,fun m h => by
          obtain ⟨_,loc,valid⟩ := m.read (h.slot i) kind
          obtain ⟨xs,rfl,size,each⟩ := array_members.mp valid
          obtain ⟨z,read⟩ := (m.scalars h).word args.1
          cases item : xs[z.toNat]? with
          | none => exact .inr ⟨rfl,by simp [runOp,liveAt_iff.mpr loc,read,item]⟩
          | some old =>
            obtain ⟨v,src,ok⟩ := m.read (h.slot j) args.2
            have updated : Entry.Data.accepts (.array n t) (.record (xs.set z.toNat v)) :=
              array_members.mpr ⟨_,rfl,by simp [size],fun y hit =>
                (List.mem_or_eq_of_mem_set hit).elim (each y) (fun eq => eq.symm ▸ ok)⟩
            exact .inl ⟨_,by simp [runOp,liveAt_iff.mpr loc,read,item,liveAt_iff.mpr src] <;> rfl,
              (h.put _ (m.write updated)).put _ (m.write (each old (List.mem_of_getElem? item)))⟩⟩
      else none
    | _ => none
  | .load d i x =>
    if args : k.sequence? a[i]! = some .words ∧ k.word a x then
      some ⟨k.putWord a d,true,rfl,fun m h => by
        obtain ⟨v,hv⟩ := m.words h args.1
        obtain ⟨n,hn⟩ := (m.scalars h).word args.2
        cases atIndex : v[n.toNat]? with
        | none => exact .inr ⟨rfl,by simp [runOp,hv,hn,atIndex]⟩
        | some x => exact .inl ⟨_,by simp [runOp,hv,hn,atIndex] <;> rfl,m.putWord h _ x⟩⟩
    else none
  | .byteLoad d i x l => match kind : k.sequence? a[i]! with
    | some (.bytes _) =>
      if idx : k.word a x then
        some ⟨k.putWord a d,true,rfl,fun {_ _ _ mem} m h => by
          obtain ⟨view,seen⟩ := m.sequence (h.slot i) kind
          have hv := readByteView_iff.mpr seen
          obtain ⟨n,hn⟩ := (m.scalars h).word idx
          by_cases bad : n.toNat + l.bytes > view.length
          · exact .inr ⟨rfl,by simp [runOp,hv,hn,bad]⟩
          · exact .inl ⟨_,by simp [runOp,hv,hn,bad] <;> rfl,m.putWord h _ (view.wordAt mem n.toNat l)⟩⟩
      else none
    | _ => none
  | .object (.view _ _ x y _) =>
    if ok : k.word a x ∧ k.word a y then k.project? a (.window ok.1 ok.2) else none
  | .object (.project _ _ x pr) =>
    if ok : k.word a x ∧ pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size then
      k.project? a (.field ok.1 ok.2) else none
  | .object (.reborrow d i) => match kind : k.whole? a[i]! with
    | some view =>
      some ⟨a.set! d view,false,rfl,fun m h => by
        obtain ⟨valid,copy⟩ := m.whole (h.slot i) kind
        obtain ⟨_,live,same,_⟩ := m.descriptor h valid
        exact .inl ⟨_,by simp [runOp,objectOp,liveAt_iff.mpr live,same] <;> rfl,h.put d (live ▸ copy)⟩⟩
    | none => match source : k.element? a[i]! with
      | some elem =>
        some ⟨a.set! d (k.subslice elem),false,rfl,fun m h => by
          obtain ⟨_,loc,valid,wrap⟩ := m.storage h source
          cases loc <;> rename_i live
          all_goals exact .inl ⟨_,by simp [runOp,objectOp,live] <;> rfl,h.put d (wrap _ _ _ valid)⟩⟩
      | none => none
  | op@(.openWindow w) => match kind : k.sequence? a[w.source]! with
    | some (.bytes width) =>
      if args : WindowOperands (k.word a) w then
        some ⟨a.set! w.dst (k.field a[w.source]! op width),true,rfl,fun {_ policy _ mem} m h => by
          obtain ⟨_,live⟩ := m.sequence (h.slot _) kind
          obtain ⟨_,ran⟩ := args.run (policy := policy) (m := mem) (fun x => (m.scalars h).word x) (readByteView_iff.mpr live)
          rcases window_outcome ran with rfl | ⟨_,_,read,inside,rfl⟩
          · exact .inr ⟨rfl,ran⟩
          exact .inl ⟨_,ran,h.put _ (m.field (readByteView_iff.mp read ▸ h.slot _) kind
            (extent_within width inside) (by subst op; exact True.intro))⟩⟩
      else none
    | _ => none
  | .object (.fill d i n) => match kind : k.data? a[i]! with
    | some t =>
      some ⟨a.set! d (k.value (.array n t)),false,rfl,fun m h => by
        obtain ⟨x,loc,ok⟩ := m.read (h.slot i) kind
        have typed : Entry.Data.accepts (.array n t) (.record (List.replicate n x)) :=
          array_members.mpr ⟨_,rfl,by simp,fun _ hit => (List.eq_of_mem_replicate hit).symm ▸ ok⟩
        exact .inl ⟨_,by simp [runOp,objectOp,liveAt_iff.mpr loc] <;> rfl,h.put _ (m.write typed)⟩⟩
    | none => none
  | .object (.read d i x shape) =>
    let ty := (Check.slotAt q.decl d).ty
    if args : k.sequence? a[i]! = some (.bytes shape.layout.size) ∧ k.word a x ∧ ObjectShape.describes p.records shape ty then
      let result := k.value (Entry.Data.item shape)
      some ⟨a.set! d result,true,rfl,fun {_ _ _ mem} m h => by
        obtain ⟨v,live⟩ := m.sequence (h.slot i) args.1
        have hv := readByteView_iff.mpr live
        obtain ⟨n,hn⟩ := (m.scalars h).word args.2.1
        by_cases bad : n.toNat ≥ v.length
        · exact .inr ⟨rfl,by simp [runOp,objectOp,hv,hn,bad]⟩
        cases item : readObject shape mem.regions[v.region]! (v.start+n.toNat*shape.layout.size)
        · exact .inr ⟨rfl,by simp [runOp,objectOp,hv,hn,bad,item]⟩
        · exact .inl ⟨_,by simp [runOp,objectOp,hv,hn,bad,item] <;> rfl,
            h.put d (m.write (Entry.Data.decoded (ObjectCodec.read_form item)))⟩⟩
    else none
  | .scalar d (.project i ⟨via,path⟩) =>
    match kind : k.projected a[i]! via path with
    | some t =>
      some ⟨a.set! d (k.value t),false,rfl,fun m h => by
        obtain ⟨_,loaded,ok⟩ := m.projection h kind
        exact .inl ⟨_,by simp [runOp,scalarResult,loaded] <;> rfl,h.put _ (m.write ok)⟩⟩
    | none => none
  | .scalar d (.tag i borrowed) => match kind : k.projected a[i]! borrowed [] with
    | some (.choice _) =>
      some ⟨k.putWord a d,false,rfl,fun m h => by
        obtain ⟨t,_,_,read,_,_⟩ := m.variant h kind
        exact .inl ⟨_,by simp [runOp,scalarResult,read] <;> rfl,m.putWord h d t.toUInt64⟩⟩
    | _ => none
  | .scalar d (.copy i) =>
    if live : k.present a[i]! then
      -- Copy the data in a protected payload. Its transfer token
      -- stays with the original until the worker moves or repacks it.
      let copied := if d == i then a[i]! else (k.data? a[i]!).elim a[i]! k.value
      some ⟨a.set! d copied,false,rfl,fun m h => by
        obtain ⟨v,loc⟩ := Option.isSome_iff_exists.mp ((m.occupied (h.slot i)).trans live)
        have cell := loc ▸ h.slot i
        refine .inl ⟨_,by simp [runOp,scalarResult,liveAt_iff.mpr loc] <;> rfl,?_⟩
        apply h.put d
        unfold copied
        split
        · exact cell
        cases item : k.data? a[i]! with
        | none => exact cell
        | some data =>
          obtain ⟨_,eq,typed⟩ := m.read cell item
          cases eq
          exact m.write typed⟩
    else none
  | .scalar d f => match kind : Scalar.result? (fun i => k.scalar? a[i]!) f with
    | some t =>
      some ⟨a.set! d (k.value (.scalar t)),ScalarInstr.canTakeFailure f,rfl,fun {_ policy _ mem} m h => by
        rcases (m.scalars h).execute (d := d) (m := mem) (policy := policy) kind with ⟨v,run,ok⟩ | refused
        · exact .inl ⟨_,run,h.put d (m.write (d := .scalar t) (.scalar ok))⟩
        · exact .inr ⟨(runOp_outcome refused).resolve_left (by simp),refused⟩⟩
    | none => none
  | .move i d =>
    if live : k.present a[i]! then
      some ⟨(a.set! i k.empty).set! d a[i]!,false,rfl,fun m h => by
        obtain ⟨v,loc⟩ := Option.isSome_iff_exists.mp ((m.occupied (h.slot i)).trans live)
        have cell := loc ▸ h.slot i
        refine .inl ⟨_,by simp [runOp,scalarResult,liveAt_iff.mpr loc] <;> rfl,?_⟩
        exact (h.put i m.vacant).put d cell⟩
    else none
  | .clear i =>
    some ⟨a.set! i k.empty,false,rfl,fun m h => .inl ⟨_,rfl,h.put _ m.vacant⟩⟩
  | .endLoans ids =>
    some ⟨k.clear a ids,false,rfl,fun m h => .inl ⟨_,rfl,h.clear _ _ _ m.vacant⟩⟩
  | .borrow d i ⟨via,path⟩ => match kind : k.projected a[i]! via path with
    | some t =>
      some ⟨a.set! d (k.ref t),false,rfl,fun m h => by
        obtain ⟨_,loaded,ok⟩ := m.projection h kind
        exact .inl ⟨_,by simp [runOp,loaded] <;> rfl,h.put _ (m.borrow ok)⟩⟩
    | none => none
  | .inject d tag xs => k.pack? p q a d xs (some tag)
  | .pack d xs => k.pack? p q a d xs none
  | .caseOf i tag xs borrowed => match kind : k.projected a[i]! borrowed [] with
    | some (.choice arms) =>
      match arm : arms[tag]? with
      | some (.product ds) =>
        let frame := if borrowed then a else a.set! i k.empty
        some ⟨k.unpack frame xs ds borrowed,true,rfl,fun {rel _ slots _} m h => by
          obtain ⟨t,vs,d,read,active,payload⟩ := m.variant h kind
          by_cases same : t = tag
          · rw [same,arm] at active
            cases active
            obtain ⟨_,eq,typed⟩ := (Entry.Data.accepts_parts rfl).mp payload
            cases eq
            have start : SlotRelation rel frame (if borrowed then slots else slots.set! i none) := by
              cases borrowed
              · exact h.put i m.vacant
              · exact h
            exact .inl ⟨_,by simp [runOp,read,same] <;> rfl,m.unpack start typed xs borrowed⟩
          · exact .inr ⟨rfl,by simp [runOp,read,same] <;> rfl⟩⟩
      | _ => none
    | _ => none
  | .unpack i xs => match shape : (k.data? a[i]!).bind Entry.Data.parts with
    | some ds =>
      some ⟨k.unpack (a.set! i k.empty) xs ds,false,rfl,fun m h => by
        obtain ⟨_,hit,fields⟩ := Option.bind_eq_some.mp shape
        obtain ⟨v,loc,typed⟩ := m.read (h.slot _) hit
        obtain ⟨_,rfl,parts⟩ := (Entry.Data.accepts_parts fields).mp typed
        exact .inl ⟨_,by simp [runOp,liveAt_iff.mpr loc] <;> rfl,
          m.unpack (h.put i m.vacant) parts _⟩⟩
    | none => none
  | .drop i =>
    if drop : k.discard a[i]! then
      some ⟨a.set! i k.empty,false,rfl,fun {_ _ _ mem} m h => by
        obtain ⟨_,loc,released⟩ := m.discard (m := mem) (h.slot i) drop
        exact .inl ⟨_,by simp [runOp,liveAt_iff.mpr loc,released] <;> rfl,h.put _ m.vacant⟩⟩
    else none
  | op =>
    if ok : WordInputs (k.word a) op then
      some ⟨WordInputs.writes k.putWord a op,Operation.canTakeFailure op,
        by cases op <;> first | rfl | contradiction,fun m h => by
          rcases ok.run (fun x => (m.scalars h).word x) h (fun row => m.putWord row) with yes | no
          · exact .inl yes
          exact .inr ⟨(runOp_outcome no).resolve_left (by simp),no⟩⟩
    else none

end DataSlots
end Vive.Core.Reference.Interleaving
