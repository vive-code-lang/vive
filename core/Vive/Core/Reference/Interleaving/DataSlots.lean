-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Bind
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

def Sequence.holds : Sequence → Option Value → Prop
  | .words, v => (∃ xs, v = some (.span xs)) ∨ ∃ id xs, v = some (.owner id xs)
  | .bytes _, v => ∃ x, v = some (.byteView x)
  | .slice, v => ∃ xs lo hi, v = some (.slice xs lo hi)

/-- The caller tracks input origins and the worker tracks unique holders.
    They share the rules for data, sequences and projected byte windows. -/
structure DataSlots (α : Type) where
  empty : α
  value : Entry.Data → α
  ref : Entry.Data → α
  data? : α → Option Entry.Data
  present : α → Bool
  select : α → List Nat → Option Entry.Data
  sequence? : α → Option Sequence
  field : α → Op → Nat → α

namespace DataSlots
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
def unpack (a : Array α) (dst : List Nat) (ds : List Entry.Data) :=
  (dst.zip ds).foldl (fun row (i,d) => row.set! i (k.value d)) a

structure Models (rel : α → Option Value → Prop) : Prop where
  vacant : rel k.empty none
  write : ∀ {d x}, d.accepts x → rel (k.value d) (some x)
  borrow : ∀ {d x}, d.accepts x → rel (k.ref d) (some (.reference x))
  read : ∀ {c v d}, rel c v → k.data? c = some d → ∃ x, v = some x ∧ d.accepts x
  sequence : ∀ {c v t}, rel c v → k.sequence? c = some t → t.holds v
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
  | slice => obtain ⟨_,lo,hi,seen⟩ := held; exact ⟨_,seen,rfl,hi-lo,by rw [readLength,liveAt_iff.mpr seen]; rfl⟩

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

private theorem Models.unpack (m : k.Models rel) (h : SlotRelation rel a s)
    (values : Entry.Members ds vs) (dst : List Nat) :
    SlotRelation rel (k.unpack a dst ds) ((dst.zip vs).foldl (fun slots (i,x) => slots.set! i (some x)) s) := by
  induction dst generalizing s a ds vs with
  | nil => exact h
  | cons i dst ih =>
    cases ds <;> cases vs <;> first | exact h | cases values.1 | skip
    obtain ⟨head,tail⟩ := Entry.Members.cons.mp values
    exact ih (h.put i (m.write head)) tail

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

private def window? (k : DataSlots α) (a : Array α) :
    (op : Op) → Option (k.Rule a op)
  | .object (.view _ _ x y _) =>
    if ok : k.word a x ∧ k.word a y then k.project? a (.window ok.1 ok.2) else none
  | .object (.project _ _ x pr) =>
    if ok : k.word a x ∧ pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size then
      k.project? a (.field ok.1 ok.2) else none
  | op@(.object (.reborrow d i)) => match kind : k.sequence? a[i]! with
    | some (.bytes n) =>
      some ⟨a.set! d (k.field a[i]! op n),false,rfl,fun m h => by
        obtain ⟨v,live⟩ := m.sequence (h.slot i) kind
        exact .inl ⟨_,by simp [runOp,objectOp,liveAt_iff.mpr live] <;> rfl,
          h.put d (m.field (child := v) (live ▸ h.slot i) kind (.refl _) (by subst op; exact True.intro))⟩⟩
    | _ => none
  | op@(.openWindow ⟨d,i,x,y,none⟩) => match kind : k.sequence? a[i]! with
    | some (.bytes width) =>
      if args : k.word a x ∧ k.word a y then
        some ⟨a.set! d (k.field a[i]! op width),true,rfl,fun m h => by
          obtain ⟨v,live⟩ := m.sequence (h.slot i) kind
          obtain ⟨off,hi⟩ := (m.scalars h).word args.1
          obtain ⟨n,hn⟩ := (m.scalars h).word args.2
          cases cut : v.window off.toNat n.toNat
          · exact .inr ⟨rfl,by simp [runOp,readWindowStart,readByteView_iff.mpr live,hi,hn,cut]⟩
          · exact .inl ⟨_,by simp [runOp,readWindowStart,readByteView_iff.mpr live,hi,hn,cut] <;> rfl,
              h.put d (m.field (live ▸ h.slot _) kind (extent_within width (ByteView.window_within cut))
                (by subst op; exact True.intro))⟩⟩
      else none
    | _ => none
  | _ => none

@[inline] def rule? (k : DataSlots α) (p : Checked) (q : CheckedProc) (a : Array α) :
    (op : Op) → Option (k.Rule a op)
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
  | .borrowCell d i x => match kind : k.contents? a[i]! with
    | some (.array _ t) =>
      if idx : k.word a x then
        some ⟨a.set! d (k.ref t),true,rfl,fun m h => by
          obtain ⟨v,loc,ok⟩ := m.contents h kind
          obtain ⟨xs,rfl,_,each⟩ := array_members.mp ok
          obtain ⟨j,read⟩ := (m.scalars h).word idx
          cases item : xs[j.toNat]? with
          | none => exact .inr ⟨rfl,by rcases loc with loc | loc <;> simp [runOp,loc,read,item]⟩
          | some y =>
            exact .inl ⟨_,by rcases loc with loc | loc <;> simp [runOp,loc,read,item] <;> rfl,
              h.put _ (m.borrow (each y (List.mem_of_getElem? item)))⟩⟩
      else none
    | _ => none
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
  | .set d x =>
    if arg : k.word a x then
      some ⟨k.putWord a d,false,rfl,fun m h => by
        obtain ⟨w,hw⟩ := (m.scalars h).word arg
        exact .inl ⟨_,by simp [runOp,hw] <;> rfl,m.putWord h _ w⟩⟩
    else none
  | .bin f d x y =>
    if args : k.word a x ∧ k.word a y then
      some ⟨k.putWord a d,false,rfl,fun m h => by
        obtain ⟨u,hu⟩ := (m.scalars h).word args.1
        obtain ⟨v,hv⟩ := (m.scalars h).word args.2
        exact .inl ⟨_,by simp [runOp,hu,hv] <;> rfl,m.putWord h d (f.eval u v)⟩⟩
    else none
  | .divmod q r x y =>
    if args : k.word a x ∧ k.word a y then
      some ⟨k.putWord (k.putWord a q) r,Operation.canTakeFailure (.divmod q r x y),rfl,fun m h => by
        obtain ⟨u,hu⟩ := (m.scalars h).word args.1
        obtain ⟨v,hv⟩ := (m.scalars h).word args.2
        by_cases zero : v = 0
        · refine .inr ⟨?_,by simp [runOp,hu,hv,zero]⟩
          cases y with
          | lit _ => cases Except.ok.inj hv; exact beq_iff_eq.mpr zero
          | reg _ => rfl
        · exact .inl ⟨_,by simp [runOp,hu,hv,zero] <;> rfl,
            m.putWord (m.putWord h q (u / v)) r (u % v)⟩⟩
    else none
  | .select f d x y l r =>
    if args : k.word a x ∧ k.word a y ∧ k.word a l ∧ k.word a r then
      some ⟨k.putWord a d,false,rfl,fun m h => by
        obtain ⟨u,hu⟩ := (m.scalars h).word args.1
        obtain ⟨v,hv⟩ := (m.scalars h).word args.2.1
        have selected : k.word a (if f.eval u v then l else r) := by split <;> first | exact args.2.2.1 | exact args.2.2.2
        obtain ⟨w,hw⟩ := (m.scalars h).word selected
        exact .inl ⟨_,by simp [runOp,hu,hv,hw] <;> rfl,m.putWord h d w⟩⟩
    else none
  | .cmp f x y =>
    if args : k.word a x ∧ k.word a y then
      some ⟨a,true,rfl,fun m h => by
        obtain ⟨u,hu⟩ := (m.scalars h).word args.1
        obtain ⟨v,hv⟩ := (m.scalars h).word args.2
        cases yes : f.eval u v
        · exact .inr ⟨rfl,by simp [runOp,hu,hv,yes]⟩
        · exact .inl ⟨_,by simp [runOp,hu,hv,yes],h⟩⟩
    else none
  | .scalar d (.project i ⟨via,path⟩) =>
    match kind : k.projected a[i]! via path with
    | some t =>
      some ⟨a.set! d (k.value t),false,rfl,fun m h => by
        obtain ⟨_,loaded,ok⟩ := m.projection h kind
        exact .inl ⟨_,by simp [runOp,scalarResult,loaded] <;> rfl,h.put _ (m.write ok)⟩⟩
    | none => none
  | .scalar d (.copy i) =>
    if live : k.present a[i]! then
      some ⟨a.set! d a[i]!,false,rfl,fun m h => by
        obtain ⟨v,loc⟩ := Option.isSome_iff_exists.mp ((m.occupied (h.slot i)).trans live)
        have cell := loc ▸ h.slot i
        refine .inl ⟨_,by simp [runOp,scalarResult,liveAt_iff.mpr loc] <;> rfl,?_⟩
        exact h.put d cell⟩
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
  | .pack d xs => match fields : xs.mapM (fun i => k.data? a[i]!) with
    | some ds =>
      let item := packed p.records (Check.slotAt q.decl d).ty ds
      some ⟨(k.clear a xs).set! d (k.value item.val),false,rfl,fun m h => by
        obtain ⟨vs,loc,typed⟩ := Entry.Data.collect fields (fun i _ found => by
          obtain ⟨v,hit,valid⟩ := m.read (h.slot i) found
          exact ⟨v,liveAt_iff.mpr hit,valid⟩)
        have data := (Entry.Data.accepts_parts item.property).mpr ⟨vs,rfl,typed⟩
        exact .inl ⟨_,by simp [runOp,loc] <;> rfl,(h.clear _ _ _ m.vacant).put _ (m.write data)⟩⟩
    | none => none
  | .unpack i xs => match shape : (k.data? a[i]!).bind Entry.Data.parts with
    | some ds =>
      some ⟨k.unpack (a.set! i k.empty) xs ds,false,rfl,fun m h => by
        obtain ⟨_,hit,fields⟩ := Option.bind_eq_some.mp shape
        obtain ⟨v,loc,typed⟩ := m.read (h.slot _) hit
        obtain ⟨_,rfl,parts⟩ := (Entry.Data.accepts_parts fields).mp typed
        exact .inl ⟨_,by simp [runOp,liveAt_iff.mpr loc] <;> rfl,
          m.unpack (h.put i m.vacant) parts _⟩⟩
    | none => none
  | .drop i => match kind : k.data? a[i]! with
    | some _ =>
      some ⟨a.set! i k.empty,false,rfl,fun m h => by
        obtain ⟨v,loc,valid⟩ := m.read (h.slot _) kind
        exact .inl ⟨_,by simp [runOp,liveAt_iff.mpr loc,Entry.Data.release valid] <;> rfl,h.put _ m.vacant⟩⟩
    | none => none
  | op => k.window? a op

end DataSlots
end Vive.Core.Reference.Interleaving
