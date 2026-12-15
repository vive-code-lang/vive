-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Partition.Edit
import Vive.Core.Native.ObjectC.Partition.Preserve
import Vive.Core.Native.ObjectC.Locals.Transfer
import Vive.C.Objects.Group.Program

namespace Vive.Core.Native.ObjectC.Partition
open Reference Reference.ObjectCodec
open Machine (Scope Match Cells Packed)
open C.Objects.Group (perform Saved)
open C.Objects.Machine (Code)
open Locals (Frozen)
variable {ctx : Scope} {s : Slots} {m : Memory} {c : Cells} {code : Code} {pc y : Nat}

/-- Read a logical member from the bytes of its physical parent. -/
theorem contents (held : Ready ctx (some row) s c) (member_ : ((leaf,off),slot) ∈ (parts row.shape).zip row.slots) :
    ctx.vars.length ≤ slot ∧ ∃ data item, c[row.owner]? = some (some (.inline data)) ∧
      s[slot]? = some (some item) ∧ aligned leaf ∧ off + leaf.layout.size ≤ data.size ∧ Packed data leaf off item := by
  obtain ⟨i,child,slot_⟩ := paired.mp member_
  obtain ⟨ok,_,data,values,parent,size,packed,fields⟩ := held.2 row rfl
  obtain ⟨item,pos,live⟩ := fields.2 i _ slot_
  obtain ⟨_,_,eq,taken,img⟩ := packed.part child
  cases eq
  cases Option.some.inj (pos.symm.trans taken)
  let path : Path row.shape [i] leaf off := .step child .root
  obtain ⟨aligned,fit⟩ := path.form ok.2.2.1
  exact ⟨(inSuffix.mp (ok.hidden _ (List.mem_of_getElem? slot_))).1,data,item,parent,live,aligned,by omega,by simpa using img⟩

theorem cell {phase : Option Layout} (test : Locals.cellEdge count j no edge ∨ out.ok = true) (st : Match ctx base m s c)
    (sig_ : Frozen passed need ctx c outer pins) (held : Ready ctx phase s c)
    (access : Locals.readable ctx need (some slot)) (elem : element ctx phase slot x count t) (dst : ctx.kind i = .reference t) (idx : ctx.words.arg j = some term)
    (ran : runOp policy s m (.borrowCell i slot j) = .ok out) :
    Locals.Follows passed ctx base m c outer pins (.borrowCell i x.slot j) (.cell i x term count t.layout.size yes edge) out yes no := by
  rcases elem with ⟨rfl,start,parent⟩ | ⟨row,hit,root,direct,member_⟩
  · obtain ⟨j,read,rest⟩ := Result.bind_ok ran
    obtain ⟨_,live,_⟩ := Result.bind_ok rest
    obtain ⟨p,item,at_,eq,old⟩ := Locals.owner st sig_ access parent live
    obtain ⟨vs,rfl,len⟩ := Locals.card old.fields
    rw [eq] at live
    apply Locals.cell test st dst idx live len _ ran
    intro k small
    have path : ObjectCodec.Path (.array count t) [k] t (x.offset+k*t.layout.size) := by
      simp only [start,Nat.zero_add]
      exact ObjectCodec.Path.item small
    obtain ⟨q,v,fields,pos,valid⟩ := Locals.child at_ old path parent.2
    exact ⟨q,v,Locals.selected vs fields,pos,valid⟩
  rw [Option.mem_toList.mp hit] at held
  obtain ⟨_,data,item,parent,live,aligned,room,packed⟩ := contents held member_
  obtain ⟨vs,rfl,len⟩ := Locals.card packed
  apply Locals.cell test st dst idx (indirect := false) (by simp [liveAt,live,Locals.wrapped]) len _ ran
  intro k small
  have path : Path (.array count t) [k] t (k*t.layout.size) := .item small
  obtain ⟨v,hit,img⟩ := path.load packed
  have limit := (path.form aligned).2
  have fit : x.offset + k*t.layout.size + t.layout.size ≤ data.size := by omega
  let q : C.Objects.Machine.Loan := ⟨x.slot,x.offset+k*t.layout.size,.inline data,0,1⟩
  have slot_ : C.Objects.Machine.slot c outer 0 x.slot = some (.inline data) := by
    simp [C.Objects.Machine.slot,root,parent]
  refine ⟨q,v,Locals.selected vs hit,?_,?_,fit,img⟩
  · simp [C.Objects.Locals.Source.locate,C.Objects.Locals.Source.owner,C.Objects.Machine.Backing.get?,direct,root,parent,guard,fit,q]
  · have ty : ctx.kind q.slot = .object row.shape := by simpa only [q,root] using (held.2 row rfl).1.1
    exact ⟨.here (ty.symm ▸ Locals.Home.object) (.head _),slot_⟩

open C.Objects.Machine (Datum)
open Machine (WordFields)

private theorem lookup (h : WordFields vs ds) (inside : j < ds.length) :
    ∃ v b tail, vs[j]? = some v ∧ ds.drop j = .number b :: tail ∧ Carrier v b := by
  induction h generalizing j with
  | nil => simp at inside
  | cons val _ ih =>
    cases j with
    | zero => exact ⟨_,_,_,rfl,rfl,val⟩
    | succ j => exact ih (by simpa using inside)

private theorem collect {ids : List Nat} (st : Match ctx base m s c)
    (words : ∀ i ∈ ids, ctx.kind i = .number Machine.wide) (read : ids.mapM (liveAt s) = .ok vs) :
    ∃ ds, WordFields vs ds ∧ ds.length = ids.length ∧ ids.mapM (fun i => c[i]?.join) = some ds := by
  induction ids generalizing vs with
  | nil => cases read; exact ⟨[],.nil,rfl,rfl⟩
  | cons i ids ih =>
    rw [List.mapM_cons] at read
    obtain ⟨v,live,more⟩ := Result.bind_ok read
    obtain ⟨_,tail,done⟩ := Result.bind_ok more
    cases done
    obtain ⟨ds,fields,len,rest⟩ := ih (fun j h => words j (.tail _ h)) tail
    have k := words i (.head _)
    obtain ⟨_,hit,form⟩ := st.live (Scope.named k) live
    rw [k] at form
    cases form with
    | number val _ => exact ⟨_,.cons val fields,by simp [len],by rw [List.mapM_cons,hit,rest]; rfl⟩

private theorem unpinned (no : i ∉ pins) : Locals.free pins (some i) :=
  fun _ h eq => no ((Option.some.inj eq).symm ▸ h)

private abbrev spread (c : Cells) (ids : List Nat) (fields : List Datum) :=
  (ids.zip fields).foldl (fun acc (i,v) => acc.set! i (some v)) c

private theorem distribute {ids : List Nat} (fields : WordFields vs ds) (st : Match ctx base m s c)
    (held : Frozen passed need ctx c outer pins) (words : ∀ i ∈ ids, ctx.kind i = .number Machine.wide)
    (free : ∀ i ∈ ids, i ∉ pins) :
    Match ctx base m (place s ids vs) (spread c ids ds) ∧ Frozen passed need ctx (spread c ids ds) outer pins := by
  induction fields generalizing s c ids with
  | nil => cases ids <;> exact ⟨st,held⟩
  | @cons v b vs ds val tail ih =>
    cases ids with
    | nil => exact ⟨st,held⟩
    | cons i ids =>
      have k := words i (.head _)
      have item : Machine.Holds ctx.alignments base m (ctx.kind i) v (.number b) :=
        k.symm ▸ .number val (Machine.wide_word b)
      have change : Machine.Change c (some i) none (c.set! i (some (.number b))) := .set trivial
      exact ih (st.updated (Scope.named k) item)
        (held.update change (unpinned (free i (.head _))) (fun _ h => h) (Locals.silent rfl))
        (fun j h => words j (.tail _ h)) (fun j h => free j (.tail _ h))

private theorem untouched {ids : List Nat} (root : ctx.kind i = .words ids.length)
    (words : ∀ k ∈ ids, ctx.kind k = .number Machine.wide) (h : j ∈ suffix ctx) :
    i ≠ j ∧ j ∉ ids :=
  ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le (Scope.named root) (inSuffix.mp h).1),
    fun hit => Nat.not_le.mpr (Scope.named (words j hit)) (inSuffix.mp h).1⟩

/-- Read the same declared member and carrier in both frames. -/
theorem projected (st : Match ctx base m s c) (root : ctx.kind i = .words n)
    (bound : j < n) (dst : ctx.kind d = .number Machine.wide)
    (ran : runOp policy s m (.scalar d (.project i ⟨false,[j]⟩)) = .ok out) :
    ∃ v vals, out = ⟨true,s.set! d (some v),m⟩ ∧ Match ctx base m out.slots vals ∧
      Machine.Change c (some d) none vals ∧ C.Objects.Group.product ⟨false,i,[d],j⟩ c = some vals := by
  obtain ⟨_,val,_⟩ := Result.bind_ok ran
  obtain ⟨_,read,_⟩ := Result.bind_ok val
  obtain ⟨_,base_,_⟩ := Result.bind_ok read
  obtain ⟨_,live,_⟩ := Result.bind_ok base_
  obtain ⟨_,hit,form⟩ := st.live (Scope.named root) live
  rw [root] at form
  cases form with
  | @words vs ds _ fields len =>
    have room : j < ds.length := by omega
    obtain ⟨v,b,tail,got,at_,carrier⟩ := lookup fields room
    have success : runOp policy s m (.scalar d (.project i ⟨false,[j]⟩)) = .ok ⟨true,s.set! d (some v),m⟩ := by
      simp [runOp,scalarResult,readPlace,readRoot,live,readFields,got,bind,Except.bind,pure,Except.pure]
    cases Except.ok.inj (success.symm.trans ran)
    refine ⟨v,c.set! d (some (.number b)),rfl,st.updated (Scope.named dst) (dst.symm ▸ .number carrier (Machine.wide_word b)),
      .set trivial,?_⟩
    simp [C.Objects.Group.product,hit,guard,show j+1 ≤ ds.length from room,at_]

theorem transfer (rule : Rule ctx plan pc pins op y stmt) (st : Match ctx base m s c) (held : Ready ctx (phase plan pc) s c)
    (frozen : Frozen passed need ctx c outer pins) (ran : runOp policy s m op = .ok out) :
    out.ok = true ∧ out.mem = m ∧ ∃ vals, Match ctx base m out.slots vals ∧ Ready ctx (phase plan y) out.slots vals ∧
      Frozen passed need ctx vals outer pins ∧
      perform id resolve base code ⟨C.label pc,c,m.regions⟩ ks (some stmt) = .go code ⟨C.label y,vals,m.regions⟩ ks := by
  induction rule with
  | word _ ih =>
    apply ih
    obtain ⟨w,live,step⟩ := Result.bind_ok ran
    obtain ⟨v,src,read⟩ := Result.bind_ok live
    cases v <;> cases read
    simpa [runOp,scalarResult,src,bind,Except.bind,pure,Except.pure] using step
  | project root bound dst free next =>
    obtain ⟨_,_,rfl,store,change,read⟩ := projected st root bound dst ran
    exact ⟨rfl,rfl,_,store,carry held next ran change,frozen.update change free (fun _ h => h) (Locals.silent rfl),
      by simp [perform,read]⟩
  | @store _ i ids ok =>
    obtain ⟨root,words,free,before,after_⟩ := ok
    obtain ⟨vs,read,done⟩ := Result.bind_ok ran
    cases done
    obtain ⟨ds,fields,len,found⟩ := collect st words read
    have item : Machine.Holds ctx.alignments base m (ctx.kind i) (.record vs) (.array ds) :=
      root.symm ▸ .words fields len
    have change : Machine.Change c (some i) none (c.set! i (some (.array ds))) := .set trivial
    rw [before] at held
    refine ⟨rfl,rfl,_,(st.retire ids).updated (Scope.named root) item,?_,
      frozen.update change (unpinned (free i (.head _))) (fun _ h => h) (Locals.silent rfl),?_⟩
    · rw [after_]
      refine ⟨?_,by simp⟩
      intro j hi _
      obtain ⟨ne,no⟩ := untouched root words hi
      change ∀ v, ((close s ids).set! i _)[j]?.join = some v → _
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne ne, closed, if_neg no]
      exact held.1 j hi (by simp)
    · change ids.mapM (fun i => c[i]?.join) = some ds at found
      simp only [perform,C.Objects.Group.product,↓reduceIte,found]
      rfl
  | @load _ i ids ok =>
    obtain ⟨root,words,free,before,after_⟩ := ok
    obtain ⟨v,src,rest⟩ := Result.bind_ok ran
    obtain ⟨_,hit,form⟩ := st.live (Scope.named root) src
    rw [root] at form
    cases form with
    | @words vs ds _ fields len =>
      cases rest
      obtain ⟨stored,stable⟩ := distribute fields (st.clear i) frozen words free
      rw [before] at held
      refine ⟨rfl,rfl,_,stored,?_,stable,?_⟩
      · rw [after_]
        refine ⟨?_,by simp⟩
        intro j hi _
        obtain ⟨ne,no⟩ := untouched root words hi
        change ∀ v, (place (s.set! i none) ids vs)[j]?.join = some v → _
        rw [away vs no, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne ne]
        exact held.1 j hi (by simp)
      · simp [perform,C.Objects.Group.product,hit,guard,len,spread]
  | unpack row ok before after_ =>
    obtain ⟨v,src,rest⟩ := Result.bind_ok ran
    cases v <;> try contradiction
    cases rest
    rw [before] at held
    obtain ⟨store,opened⟩ := unpack st held ok src
    exact ⟨rfl,rfl,c,store,after_.symm ▸ opened,frozen,rfl⟩
  | pack row ok before after_ =>
    obtain ⟨vals,reads,done⟩ := Result.bind_ok ran
    cases done
    rw [before] at held
    obtain ⟨store,closed⟩ := pack st held reads
    exact ⟨rfl,rfl,c,store,after_.symm ▸ closed,frozen,rfl⟩
  | @read src dst x w k _ row before site free next =>
    obtain ⟨root,direct,bound,⟨⟨leaf,off⟩,slot⟩,member_,rfl,rfl,spec,rfl,rfl⟩ := site
    obtain ⟨_,data,item,parent,live,aligned,room,img⟩ := contents (before ▸ held) member_
    let value := C.Objects.Locals.copyAt (stage leaf) data x.offset leaf.layout.size
    have val := Locals.materializeAt (req := ctx.alignments) (base := base) (m := m) img aligned room
    have change : Machine.Change c (some dst) none (c.set! dst (some value)) := .set (by
      unfold value C.Objects.Locals.copyAt
      split <;> trivial)
    have more := carry held next ran change
    have kept := frozen.update change free (fun _ h => h) (Locals.silent rfl)
    simp [runOp,scalarResult,liveAt,live,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    refine ⟨rfl,rfl,_,st.updated bound (spec.symm ▸ val),more,kept,?_⟩
    simp [perform,C.Objects.Locals.Block.eval,C.Objects.Locals.Source.locate,C.Objects.Locals.Source.owner,
      direct,root,C.Objects.Machine.Backing.get?,parent,room,guard,C.Objects.Locals.write,st.size,bound,C.Objects.Locals.copy,value]
  | @flag _ dst off b row ok before after_ free target =>
    cases ran
    rw [before] at held
    obtain ⟨data,change,store,next⟩ := assign st held target (bit b)
    rw [flagWidth] at change
    have limit : row.owner < c.size := st.size.symm ▸ ok.visible
    have safe : Locals.free pins (some row.owner) := by
      intro i hi h
      exact free (Option.some.inj h ▸ hi)
    have same := frozen.update (Machine.Change.set (origin := none) (v := .inline data) trivial) safe
      (fun _ h => h) (Locals.silent rfl)
    refine ⟨rfl,rfl,_,store,after_.symm ▸ next,same,?_⟩
    simp [perform,C.Objects.Locals.Block.eval,←word.eq_def,change,C.Objects.Locals.write,limit]

end Vive.Core.Native.ObjectC.Partition
