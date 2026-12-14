-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Bind
import Vive.Core.Reference.Interleaving.Scalars
import Vive.Core.Reference.Refusal
import Vive.Core.Reference.Interleaving.CallTree.Serial
import Vive.Core.Reference.Interleaving.ObjectCells

namespace Vive.Core.Reference.Interleaving
open scoped Vive.Core.Result
open FrameOccupancy.Composition (Layout layout)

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
  fields? : α → Option Fields
  sequence? : α → Option Sequence
  item? : ObjectShape → Layout → Option α
  field : α → Op → Nat → α

namespace DataSlots
variable {α : Type} [Inhabited α] (k : DataSlots α)

def projected (c : α) (via : Bool) : Option Fields :=
  if via then k.fields? c else (k.data? c).map Entry.Data.readable

def scalar? (c : α) : Option Scalar :=
  match k.data? c with | some (.scalar t) => some t | _ => none
def word (a : Array α) (x : Arg) := Scalar.operand (fun i => k.scalar? a[i]!) x = some .word
instance (a x) : Decidable (k.word a x) := by unfold word; infer_instance
def clear (a : Array α) (ids : List Nat) := ids.foldl (fun row i => row.set! i k.empty) a
def unpack (a : Array α) (dst : List Nat) (ks : List Scalar) :=
  (dst.zip ks).foldl (fun row (i,t) => row.set! i (k.value (.scalar t))) a

structure Models (rel : α → Option Value → Prop) : Prop where
  vacant : rel k.empty none
  write : ∀ {d x}, d.accepts x → rel (k.value d) (some x)
  borrow : ∀ {d x}, d.accepts x → rel (k.ref d) (some (.reference x))
  read : ∀ {c v d}, rel c v → k.data? c = some d → ∃ x, v = some x ∧ d.accepts x
  sequence : ∀ {c v t}, rel c v → k.sequence? c = some t → t.holds v
  item : ∀ {rs obj ty data offset v c}, ObjectShape.describes rs obj ty → readObject obj data offset = some v →
    k.item? obj (layout rs ty) = some c → rel c (some v)
  field : ∀ {c parent child width n op}, rel c (some (.byteView parent)) → k.sequence? c = some (.bytes width) →
    ByteOrigin.Within (extent width parent) (extent n child) → (Coordinate.ofOp op).valid parent.start (extent n child) →
    rel (k.field c op n) (some (.byteView child))
  target : ∀ {c v f}, rel c v → k.fields? c = some f → ∃ x, v = some (.reference x) ∧ Fields.accepts f x
  occupied : ∀ {c v}, rel c v → v.isSome = k.present c

/-- Success transforms the row. A possible refusal retains it. -/
structure Rule (a : Array α) (op : Op) (e : Array α × Bool) : Prop where
  serial : CallTree.serial op
  sound : ∀ {rel policy s mem}, k.Models rel → SlotRelation rel a s →
    (∃ out, runOp policy s mem op = .ok ⟨true,out,mem⟩ ∧ SlotRelation rel e.1 out) ∨
    (e.2 = true ∧ runOp policy s mem op = .ok ⟨false,s,mem⟩)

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
  change k.scalar? a[i]! = some t at found
  unfold scalar? at found
  split at found <;> cases found
  obtain ⟨v,hv,typed⟩ := m.read (h.slot i) ‹_›
  exact ⟨v,liveAt_iff.mpr hv,typed⟩

private theorem Models.projection (m : k.Models rel) (h : SlotRelation rel a s)
    (kind : k.projected a[i]! via = some fields) :
    ∃ v, readPlace s i ⟨via,[]⟩ = .ok v ∧ Fields.accepts fields v := by
  cases via with
  | true =>
    obtain ⟨_,loc,shape⟩ := m.target (h.slot i) kind
    exact ⟨_,Entry.target true (liveAt_iff.mpr loc),shape⟩
  | false =>
    obtain ⟨_,data,rfl⟩ := Option.map_eq_some.mp kind
    obtain ⟨_,loc,shape⟩ := m.read (h.slot i) data
    exact ⟨_,Entry.target false (liveAt_iff.mpr loc),Entry.Data.canRead shape⟩

private theorem descend (start : readPlace s i root = .ok v) (accept : Scalar.shaped t path v) :
    ∃ x, readPlace s i (root.extend path.reverse) = .ok x ∧ t.accepts x := by
  induction path generalizing root v with
  | nil => exact ⟨v,start,accept⟩
  | cons j rest ih =>
    cases v <;> try contradiction
    rename_i fields
    obtain ⟨child,atField,sub⟩ := accept
    have next : readPlace s i (root.extend [j]) = .ok child := by
      rw [readPlace_extend,start]
      conv => lhs; whnf
      simp [atField,pure,Except.pure]
    simpa [PlacePath.extend,List.append_assoc] using ih next sub

private theorem Models.unpack (m : k.Models rel) (h : SlotRelation rel a s) (values : Entry.Values ks vs) (dst : List Nat) :
    SlotRelation rel (k.unpack a dst ks) ((dst.zip vs).foldl (fun slots (i,x) => slots.set! i (some x)) s) := by
  induction values generalizing dst s a with
  | nil => cases dst <;> exact h
  | cons head rest ih =>
    cases dst with
    | nil => exact h
    | cons i dst => exact ih (h.put i (m.write (d := .scalar _) head)) dst

private theorem release (good : Entry.Data.accepts t x) : Reference.release x mem = mem := by
  cases t with
  | scalar k => cases k <;> cases x <;> first | contradiction | simp [Reference.release]
  | product ts => cases x <;> first | contradiction | exact Entry.Values.release good

@[inline] private def putWord (k : DataSlots α) (a : Array α) (i : Nat) :=
  a.set! i (k.value (.scalar .word))

private theorem Models.putWord (m : k.Models rel) (h : SlotRelation rel a s) (i : Nat) (v : UInt64) :
    SlotRelation rel (k.putWord a i) (s.set! i (some (.word v))) :=
  h.put i (m.write (d := .scalar .word) (x := .word v) True.intro)

private def project? (k : DataSlots α) (a : Array α)
    (proj : Projection (k.word a) op d i parent child) : Option {e // k.Rule a op e} :=
  match kind : k.sequence? a[i]! with
  | some (.bytes width) =>
    if ok : max 1 width = parent ∧ 1 ≤ child then
      some ⟨(a.set! d (k.field a[i]! op child),true),⟨by cases proj <;> rfl,fun {_ policy _ mem} m h => by
        obtain ⟨_,live⟩ := m.sequence (h.slot i) kind
        rcases proj.run (policy := policy) (m := mem) (m.scalars h).word ok.1 ok.2 (readByteView_iff.mpr live) with
          refused | ⟨_,done,inside,where_⟩
        · exact .inr ⟨rfl,refused⟩
        exact .inl ⟨_,done,h.put d (m.field (live ▸ h.slot i) kind inside where_)⟩⟩⟩
    else none
  | _ => none

private def window? (k : DataSlots α) (a : Array α) :
    (op : Op) → Option {e // k.Rule a op e}
  | .object (.view _ _ x y _) =>
    if ok : k.word a x ∧ k.word a y then k.project? a (.window ok.1 ok.2) else none
  | .object (.project _ _ x pr) =>
    if ok : k.word a x ∧ pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size then
      k.project? a (.field ok.1 ok.2) else none
  | op@(.object (.reborrow d i)) => match kind : k.sequence? a[i]! with
    | some (.bytes n) =>
      some ⟨(a.set! d (k.field a[i]! op n),false),⟨rfl,fun m h => by
        obtain ⟨v,live⟩ := m.sequence (h.slot i) kind
        exact .inl ⟨_,by simp [runOp,objectOp,liveAt_iff.mpr live] <;> rfl,
          h.put d (m.field (child := v) (live ▸ h.slot i) kind (.refl _) (by subst op; exact True.intro))⟩⟩⟩
    | _ => none
  | op@(.openWindow ⟨d,i,x,y,none⟩) => match kind : k.sequence? a[i]! with
    | some (.bytes width) =>
      if args : k.word a x ∧ k.word a y then
        some ⟨(a.set! d (k.field a[i]! op width),true),⟨rfl,fun m h => by
          obtain ⟨v,live⟩ := m.sequence (h.slot i) kind
          obtain ⟨off,hi⟩ := (m.scalars h).word args.1
          obtain ⟨n,hn⟩ := (m.scalars h).word args.2
          cases cut : v.window off.toNat n.toNat
          · exact .inr ⟨rfl,by simp [runOp,readWindowStart,readByteView_iff.mpr live,hi,hn,cut]⟩
          · exact .inl ⟨_,by simp [runOp,readWindowStart,readByteView_iff.mpr live,hi,hn,cut] <;> rfl,
              h.put d (m.field (live ▸ h.slot _) kind (extent_within width (ByteView.window_within cut))
                (by subst op; exact True.intro))⟩⟩⟩
      else none
    | _ => none
  | _ => none

@[inline] def rule? (k : DataSlots α) (p : Checked) (q : CheckedProc) (a : Array α) :
    (op : Op) → Option {e // k.Rule a op e}
  | .len d i =>
    if kind : (k.sequence? a[i]!).isSome then
      some ⟨(k.putWord a d,false),⟨rfl,fun m h => by
        obtain ⟨_,_,_,n,seen⟩ := m.descriptor h kind
        exact .inl ⟨_,by simp [runOp,seen] <;> rfl,m.putWord h _ n.toUInt64⟩⟩⟩
    else none
  | .load d i x =>
    if args : k.sequence? a[i]! = some .words ∧ k.word a x then
      some ⟨(k.putWord a d,true),⟨rfl,fun m h => by
        obtain ⟨v,hv⟩ := m.words h args.1
        obtain ⟨n,hn⟩ := (m.scalars h).word args.2
        cases atIndex : v[n.toNat]? with
        | none => exact .inr ⟨rfl,by simp [runOp,hv,hn,atIndex]⟩
        | some x => exact .inl ⟨_,by simp [runOp,hv,hn,atIndex] <;> rfl,m.putWord h _ x⟩⟩⟩
    else none
  | .byteLoad d i x l => match kind : k.sequence? a[i]! with
    | some (.bytes _) =>
      if idx : k.word a x then
        some ⟨(k.putWord a d,true),⟨rfl,fun {_ _ _ mem} m h => by
          obtain ⟨view,seen⟩ := m.sequence (h.slot i) kind
          have hv := readByteView_iff.mpr seen
          obtain ⟨n,hn⟩ := (m.scalars h).word idx
          by_cases bad : n.toNat + l.bytes > view.length
          · exact .inr ⟨rfl,by simp [runOp,hv,hn,bad]⟩
          · exact .inl ⟨_,by simp [runOp,hv,hn,bad] <;> rfl,m.putWord h _ (view.wordAt mem n.toNat l)⟩⟩⟩
      else none
    | _ => none
  | .object (.read d i x shape) =>
    let ty := q.decl.slots[d]!.ty
    if args : k.sequence? a[i]! = some (.bytes shape.layout.size) ∧ k.word a x ∧ ObjectShape.describes p.records shape ty then
      match known : k.item? shape (layout p.records ty) with
      | some result =>
        some ⟨(a.set! d result,true),⟨rfl,fun {_ _ _ mem} m h => by
          obtain ⟨v,live⟩ := m.sequence (h.slot i) args.1
          have hv := readByteView_iff.mpr live
          obtain ⟨n,hn⟩ := (m.scalars h).word args.2.1
          by_cases bad : n.toNat ≥ v.length
          · exact .inr ⟨rfl,by simp [runOp,objectOp,hv,hn,bad]⟩
          cases item : readObject shape mem.regions[v.region]! (v.start+n.toNat*shape.layout.size)
          · exact .inr ⟨rfl,by simp [runOp,objectOp,hv,hn,bad,item]⟩
          · exact .inl ⟨_,by simp [runOp,objectOp,hv,hn,bad,item] <;> rfl,
              h.put d (m.item args.2.2 item known)⟩⟩⟩
      | none => none
    else none
  | .set d x =>
    if arg : k.word a x then
      some ⟨(k.putWord a d,false),⟨rfl,fun m h => by
        obtain ⟨w,hw⟩ := (m.scalars h).word arg
        exact .inl ⟨_,by simp [runOp,hw] <;> rfl,m.putWord h _ w⟩⟩⟩
    else none
  | .bin f d x y =>
    if args : k.word a x ∧ k.word a y then
      some ⟨(k.putWord a d,false),⟨rfl,fun m h => by
        obtain ⟨u,hu⟩ := (m.scalars h).word args.1
        obtain ⟨v,hv⟩ := (m.scalars h).word args.2
        exact .inl ⟨_,by simp [runOp,hu,hv] <;> rfl,m.putWord h d (f.eval u v)⟩⟩⟩
    else none
  | .divmod q r x y =>
    if args : k.word a x ∧ k.word a y then
      some ⟨(k.putWord (k.putWord a q) r,Operation.canTakeFailure (.divmod q r x y)),⟨rfl,fun m h => by
        obtain ⟨u,hu⟩ := (m.scalars h).word args.1
        obtain ⟨v,hv⟩ := (m.scalars h).word args.2
        by_cases zero : v = 0
        · refine .inr ⟨?_,by simp [runOp,hu,hv,zero]⟩
          cases y with
          | lit _ => cases Except.ok.inj hv; exact beq_iff_eq.mpr zero
          | reg _ => rfl
        · exact .inl ⟨_,by simp [runOp,hu,hv,zero] <;> rfl,
            m.putWord (m.putWord h q (u / v)) r (u % v)⟩⟩⟩
    else none
  | .select f d x y l r =>
    if args : k.word a x ∧ k.word a y ∧ k.word a l ∧ k.word a r then
      some ⟨(k.putWord a d,false),⟨rfl,fun m h => by
        obtain ⟨u,hu⟩ := (m.scalars h).word args.1
        obtain ⟨v,hv⟩ := (m.scalars h).word args.2.1
        have selected : k.word a (if f.eval u v then l else r) := by split <;> first | exact args.2.2.1 | exact args.2.2.2
        obtain ⟨w,hw⟩ := (m.scalars h).word selected
        exact .inl ⟨_,by simp [runOp,hu,hv,hw] <;> rfl,m.putWord h d w⟩⟩⟩
    else none
  | .cmp f x y =>
    if args : k.word a x ∧ k.word a y then
      some ⟨(a,true),⟨rfl,fun m h => by
        obtain ⟨u,hu⟩ := (m.scalars h).word args.1
        obtain ⟨v,hv⟩ := (m.scalars h).word args.2
        cases yes : f.eval u v
        · exact .inr ⟨rfl,by simp [runOp,hu,hv,yes]⟩
        · exact .inl ⟨_,by simp [runOp,hu,hv,yes],h⟩⟩⟩
    else none
  | .scalar d (.project i ⟨via,path⟩) =>
    match kind : k.projected a[i]! via with
    | some fields =>
      match readable : fields.lookup path with
      | some t =>
        some ⟨(a.set! d (k.value (.scalar t)),false),⟨rfl,fun m h => by
          obtain ⟨_,loc,shape⟩ := m.projection h kind
          obtain ⟨_,loaded,ok⟩ := descend loc (shape _ _ readable)
          simp only [PlacePath.extend,List.reverse_reverse,List.append_nil] at loaded
          exact .inl ⟨_,by simp [runOp,scalarResult,loaded] <;> rfl,
            h.put _ (m.write (d := .scalar _) ok)⟩⟩⟩
      | none => none
    | none => none
  | .scalar d (.copy i) =>
    if live : k.present a[i]! then
      some ⟨(a.set! d a[i]!,false),⟨rfl,fun m h => by
        obtain ⟨v,loc⟩ := Option.isSome_iff_exists.mp ((m.occupied (h.slot i)).trans live)
        have cell := loc ▸ h.slot i
        refine .inl ⟨_,by simp [runOp,scalarResult,liveAt_iff.mpr loc] <;> rfl,?_⟩
        exact h.put d cell⟩⟩
    else none
  | .scalar d f => match kind : Scalar.result? (fun i => k.scalar? a[i]!) f with
    | some t =>
      some ⟨(a.set! d (k.value (.scalar t)),ScalarInstr.canTakeFailure f),⟨rfl,fun {_ policy _ mem} m h => by
        rcases (m.scalars h).execute (d := d) (m := mem) (policy := policy) kind with ⟨v,run,ok⟩ | refused
        · exact .inl ⟨_,run,h.put d (m.write (d := .scalar t) ok)⟩
        · exact .inr ⟨(runOp_outcome refused).resolve_left (by simp),refused⟩⟩⟩
    | none => none
  | .move i d =>
    if live : k.present a[i]! then
      some ⟨((a.set! i k.empty).set! d a[i]!,false),⟨rfl,fun m h => by
        obtain ⟨v,loc⟩ := Option.isSome_iff_exists.mp ((m.occupied (h.slot i)).trans live)
        have cell := loc ▸ h.slot i
        refine .inl ⟨_,by simp [runOp,scalarResult,liveAt_iff.mpr loc] <;> rfl,?_⟩
        exact (h.put i m.vacant).put d cell⟩⟩
    else none
  | .clear i =>
    some ⟨(a.set! i k.empty,false),⟨rfl,fun m h => .inl ⟨_,rfl,h.put _ m.vacant⟩⟩⟩
  | .endLoans ids =>
    some ⟨(k.clear a ids,false),⟨rfl,fun m h => .inl ⟨_,rfl,h.clear _ _ _ m.vacant⟩⟩⟩
  | .borrow d i ⟨false,[]⟩ => match kind : k.data? a[i]! with
    | some t =>
      some ⟨(a.set! d (k.ref t),false),⟨rfl,fun m h => by
        obtain ⟨v,loc,valid⟩ := m.read (h.slot _) kind
        exact .inl ⟨_,by simp [runOp,Entry.target false (liveAt_iff.mpr loc)] <;> rfl,
          h.put _ (m.borrow valid)⟩⟩⟩
    | none => none
  | .pack d xs => match shape : xs.mapM (fun i => k.scalar? a[i]!) with
    | some ts =>
      some ⟨((k.clear a xs).set! d (k.value (.product ts)),false),⟨rfl,fun m h => by
        obtain ⟨vs,loc,typed⟩ := Entry.Values.collect shape (m.scalars h)
        exact .inl ⟨_,by simp [runOp,loc] <;> rfl,
          (h.clear _ _ _ m.vacant).put _ (m.write (d := .product _) (x := .record vs) typed)⟩⟩⟩
    | none => none
  | .unpack i xs => match shape : k.data? a[i]! with
    | some (.product ts) =>
      some ⟨(k.unpack (a.set! i k.empty) xs ts,false),⟨rfl,fun m h => by
        obtain ⟨v,loc,typed⟩ := m.read (h.slot _) shape
        cases v <;> try contradiction
        exact .inl ⟨_,by simp [runOp,liveAt_iff.mpr loc] <;> rfl,
          m.unpack (h.put i m.vacant) typed _⟩⟩⟩
    | _ => none
  | .drop i => match kind : k.data? a[i]! with
    | some _ =>
      some ⟨(a.set! i k.empty,false),⟨rfl,fun m h => by
        obtain ⟨v,loc,valid⟩ := m.read (h.slot _) kind
        exact .inl ⟨_,by simp [runOp,liveAt_iff.mpr loc,release valid] <;> rfl,h.put _ m.vacant⟩⟩⟩
    | none => none
  | op => k.window? a op

end DataSlots
end Vive.Core.Reference.Interleaving
