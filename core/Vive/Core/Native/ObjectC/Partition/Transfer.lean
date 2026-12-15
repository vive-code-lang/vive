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
