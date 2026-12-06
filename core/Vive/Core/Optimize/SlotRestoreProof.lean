-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.SlotRestore
import Vive.Core.CallFrameProof
import Vive.Core.ReferenceHistory
import Vive.Core.Reference.ElementLoan
import Vive.Core.Native.Instructions

namespace Vive.Core.SlotRestore
open Reference
variable {s : Slots} {i j k : Nat} {fs : List Nat} {vs : List Value} {h g : Holder}

private def descend : List Nat → Value → Option Value
  | [], v => some v
  | i::path,.record xs => xs[i]?.bind (descend path)
  | _,_ => none

/-- Any read of this logical place must recover the same indexed store. -/
private def Located (h : Holder) (s : Slots) (v : Value) :=
  ∀ x, liveAt s h.slot = .ok x → descend h.fields x = some v

private theorem readInst (h : liveAt (s.set! i (some v)) i = .ok x) : x = v := by
  by_cases inside : i < s.size
  · simpa [liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside] using h.symm
  · simp [liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,inside] at h

private theorem gather {fs : List Nat} (reads : fs.mapM (liveAt s) = .ok vs) (hit : fs[j]? = some k) :
    ∃ v, vs[j]? = some v ∧ liveAt s k = .ok v := by
  induction fs generalizing j vs with
  | nil => simp at hit
  | cons i rest ih =>
    rw [List.mapM_cons] at reads
    obtain ⟨v,found,next⟩ := Result.bind_ok reads
    obtain ⟨xs,more,done⟩ := Result.bind_ok next
    cases done
    cases j with
    | zero => cases hit; exact ⟨v,rfl,found⟩
    | succ j => exact ih (vs := xs) (j := j) more hit

private def scatter (s : Slots) (fs : List Nat) (vs : List Value) :=
  (fs.zip vs).foldl (fun frame (i,v) => frame.set! i (some v)) s

private theorem scatter_away (away : k ∉ fs) : (scatter s fs vs)[k]? = s[k]? := by
  induction fs generalizing s vs with
  | nil => rfl
  | cons i fields ih =>
    cases vs with
    | nil => rfl
    | cons v vals =>
      simp only [List.mem_cons,not_or] at away
      change (scatter (s.set! i (some v)) fields vals)[k]? = _
      rw [ih away.2]
      simp [Array.set!_eq_setIfInBounds, Ne.symm away.1]

private theorem scatter_read (field : fs[j]? = some k) (val : vs[j]? = some v)
    (last : k ∉ fs.drop (j+1)) (read : liveAt (scatter s fs vs) k = .ok x) : x = v := by
  induction fs generalizing s vs j with
  | nil => simp at field
  | cons i fields ih =>
    cases vs with
    | nil => simp at val
    | cons u vals =>
      change liveAt (scatter (s.set! i (some u)) fields vals) k = .ok x at read
      cases j with
      | zero =>
        cases field
        cases val
        change k ∉ fields at last
        rw [liveAt,scatter_away last] at read
        exact readInst read
      | succ j => exact ih field val last read

private theorem relocated (raw : runOp policy s m op = .ok out) (there : h.relocated? op = some g)
    (before : Located h s v) : Located g out.slots v := by
  unfold Holder.relocated? at there
  split at there
  · rename_i dst fs
    obtain ⟨j,found,someg⟩ := Option.bind_eq_some.mp there
    cases someg
    have hit : fs[j]? = some h.slot := by
      obtain ⟨bound,test,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      simp [bound,beq_iff_eq.mp test]
    obtain ⟨vs,read,done⟩ := Result.bind_ok raw
    cases done
    obtain ⟨inner,assigned,source⟩ := gather read hit
    intro r result
    cases readInst result
    simpa [descend,assigned] using before _ source
  · rename_i src fs
    simp only [guard,bind,pure] at there
    split at there <;> try contradiction
    rename_i eq
    cases beq_iff_eq.mp eq
    split at there <;> try contradiction
    rename_i j rest path
    simp only [Option.some_bind] at there
    obtain ⟨dst,field,there⟩ := Option.bind_eq_some.mp there
    split at there <;> try contradiction
    rename_i last
    cases there
    obtain ⟨payload,read,done⟩ := Result.bind_ok raw
    cases payload <;> try contradiction
    rename_i vs
    cases done
    have sel := before _ read
    rw [path,descend] at sel
    obtain ⟨v0,found,sel⟩ := Option.bind_eq_some.mp sel
    intro r next
    have spare : dst ∉ fs.drop (j+1) := by simpa using last
    cases scatter_read field found spare next
    exact sel
  · contradiction

private def Available (table : Holder) (idx : Arg) (s : Slots) :=
  ∃ pos count cells, readArg s idx = .ok pos ∧ Located table s (.indexed count cells) ∧ cells[pos.toNat]? = some none

private def Unchanged (op : Op) (ok : Bool) (s t : Slots) :=
  ∀ i, CallFrame.keeps {} i ok op → t[i]? = s[i]?

private theorem unchangedWord (still : stableIndex idx op ok) (same : Unchanged op ok s t) :
    readArg t idx = readArg s idx := by
  cases idx with
  | lit n => rfl
  | reg i => simp only [readArg,liveAt,same i still]

private theorem nowVacant (ran : runOp policy s m (.stake table idx elem) = .ok out) (success : out.ok)
    (apart : table ≠ elem) (stable : stableIndex idx (.stake table idx elem) true) :
    Available ⟨table,[]⟩ idx out.slots := by
  have kept : readArg out.slots idx = readArg s idx :=
    unchangedWord stable (by intro i hit; exact CallFrame.primitive_frame ran (by simpa [success] using hit))
  obtain ⟨⟨count,cells⟩,_,read⟩ := Result.bind_ok ran
  obtain ⟨pos,word,read⟩ := Result.bind_ok read
  have known := kept.trans word
  dsimp only at read
  split at read <;> cases read
  · rename_i item found
    have bound : pos.toNat < cells.size := by
      by_cases wide : pos.toNat < cells.size
      · exact wide
      rw [getElem?_neg cells _ wide] at found
      contradiction
    refine ⟨pos,count-1,cells.set! pos.toNat none,known,?_,?_⟩
    · intro x h
      rw [liveAt,Range.set_other elem _ table (by simpa using apart)] at h
      cases readInst h
      rfl
    · simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt bound]
  · contradiction

private theorem puts (ready : Available ⟨table,[]⟩ idx s) (ran : runOp policy s m (.sput table idx elem) = .ok out) :
    out.ok := by
  obtain ⟨pos,n,cells,word,located,vacant⟩ := ready
  obtain ⟨v,read,rest⟩ := Result.bind_ok ran
  obtain ⟨u,hit,value⟩ := Result.bind_ok read
  have same := located _ hit
  cases Option.some.inj same
  cases value
  simp only [word,bind,Except.bind,vacant] at rest
  obtain ⟨_,_,done⟩ := Result.bind_ok rest
  cases done
  rfl

private theorem intact (old : Located h s v) (same : t[h.slot]? = s[h.slot]?) : Located h t v := by
  intro x hit
  apply old
  simpa only [liveAt, same] using hit

private theorem returns : Unchanged (.call name types args ws) ok s (restoreArgs (moveArgs s args) args values) := by
  intro i kept
  apply Range.call_other
  intro member
  obtain ⟨pos,at_⟩ := List.mem_iff_getElem?.mp member
  have test := List.all_eq_true.mp kept (i,pos) (List.mem_zipIdx_iff_getElem?.mpr at_)
  simp at test

/-- Value lifted from a store by the most recent successful take. This
    annotation belongs to the proof history, outside the executable pass. -/
def removed? (s : Slots) (op : Op) : Option Value := do
  let .stake table idx _ := op | none
  let (_,cells) ← (readIndexed s table).toOption
  let pos ← (readArg s idx).toOption
  cells[pos.toNat]?.join

private theorem removed (raw : runOp policy s m (.stake table idx elem) = .ok out) :
    if out.ok then ∃ value, removed? s (.stake table idx elem) = some value ∧ Located ⟨elem,[]⟩ out.slots value
    else removed? s (.stake table idx elem) = none := by
  obtain ⟨⟨count,cells⟩,lookup,read⟩ := Result.bind_ok raw
  obtain ⟨pos,word,rest⟩ := Result.bind_ok read
  have extract : removed? s (.stake table idx elem) = cells[pos.toNat]?.join := by simp [removed?, lookup, word,Except.toOption]
  dsimp only at rest
  split at rest <;> cases rest
  · rename_i value hit
    exact ⟨_,extract.trans hit,fun _ read => congrArg some (readInst read)⟩
  · rename_i missing
    change removed? s _ = none
    rw [extract]
    cases h : cells[pos.toNat]?.join with
    | none => rfl
    | some v => exact False.elim (missing v h)

structure Frame where
  slots : Slots
  original : Option Value

def Frame.advance (f : Frame) (ins : Option Instr) :=
  match ins with
  | some (.step op ..) => (removed? f.slots op).or f.original
  | _ => f.original

def TakenStep (p : CheckedProc) (policy : RunPolicy) (pc : Nat) (x : Frame) (dst : Nat) (y : Frame) :=
  RawStep p policy pc x.slots dst y.slots ∧ y.original = x.advance p.code[pc]?

theorem traced (seen : Analysis.Visit (RawStep p policy) start i s) :
    ∃ origin, Analysis.Visit (TakenStep p policy) ⟨start,none⟩ i ⟨s,origin⟩ := by
  induction seen with
  | entry => exact ⟨none,.entry⟩
  | next _ move ih =>
    obtain ⟨v,prior⟩ := ih
    exact ⟨_,.next prior ⟨move,rfl⟩⟩

/-- The only possible changes to a resident projection are byte loans
    returned to it. The native return of such a loan is a control edge.
    In the logical interpreter it replaces the buffer's byte sequence. -/
inductive ViaLoan (old : Value) : Value → Prop where
  | same : ViaLoan old old
  | returned {s : Slots} (via : ViaLoan old v) (read : liveAt s src = .ok v)
      (restore : returnOctets s m loan src edit = .ok (y,m')) : ViaLoan old y

theorem ViaLoan.nonBuffer (via : ViaLoan x y) (plain : ∀ cap xs, x ≠ .buffer cap xs) : x = y := by
  induction via with
  | same => rfl
  | @returned v _ _ _ edit _ _ _ prev read restore ih =>
    cases ih
    cases edit
    · exact Except.ok.inj (read.symm.trans (ElementLoan.held restore))
    · obtain ⟨_,_,more⟩ := Result.bind_ok restore
      obtain ⟨value,hit,more⟩ := Result.bind_ok more
      cases Except.ok.inj (read.symm.trans hit)
      simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at more
      cases x <;> first | contradiction | exact (plain _ _ rfl).elim

/-- Loan returns are the exceptional payload edges in the analysis. Their
    native instructions leave every field of the descriptor untouched. -/
theorem loanStatement :
    Native.Instructions.emitOp e plans pc (.returnOctets loan src edit) y n body gate fp fit =
      .ok (C.go y) := rfl

def part (x : Value) (j : Nat) := descend (Holder.part 0 j).fields x

private def Marks (v : Vacancy) (s : Slots) (original : Value) :=
  ∀ j h x, v.origins[j]?.join = some h → part original j = some x →
    ∃ y, Located h s y ∧ ViaLoan x y

private def Known (v : Vacancy) (s : Frame) :=
  ∃ original, s.original = some original ∧ Marks v s.slots original

private theorem captured (issued : Located ⟨elem,[]⟩ s original) :
    Marks (Vacancy.captured table idx elem width) s original := by
  intro j h x hit at_
  obtain ⟨_,found,eq⟩ := Option.bind_eq_some.mp hit
  obtain ⟨bound,at_j⟩ := Array.getElem?_eq_some_iff.mp found
  simp [Vacancy.captured] at at_j
  cases at_j
  cases eq
  refine ⟨x,?_,.same⟩
  intro r read
  cases j <;> simp only [Holder.part] at read ⊢ <;>
    cases Option.some.inj (issued r read) <;> exact at_

private theorem shared_origin {xs ys : Array (Option Holder)}
    (shared_ : (xs.zipWith shared ys)[j]?.join = some h) : ys[j]?.join = some h := by
  obtain ⟨v,hit,same⟩ := Option.bind_eq_some.mp shared_
  obtain ⟨a,b,_,right,agree⟩ := Array.getElem?_zipWith_eq_some.mp hit
  rw [right]
  unfold shared at agree
  split at agree <;> simp_all

private def RestoreLoan (op : Op) (s t : Slots) :=
  ∀ {dst src edit x y}, op = .returnOctets dst src edit → Located ⟨src,[]⟩ s y → ViaLoan x y →
    ∃ z, Located ⟨src,[]⟩ t z ∧ ViaLoan x z

private theorem returnsLoan (ran : runOp policy s m op = .ok out) : RestoreLoan op s out.slots := by
  intro dst src edit x y op before history
  cases op
  obtain ⟨⟨v,m'⟩,restore,done⟩ := Result.bind_ok ran
  cases done
  obtain ⟨_,_,rest⟩ := Result.bind_ok restore
  obtain ⟨q,read,_⟩ := Result.bind_ok rest
  cases Option.some.inj (before q read)
  exact ⟨v,fun _ hit => congrArg some (readInst hit),.returned history read restore⟩

private def Relocation (op : Op) (s t : Slots) :=
  ∀ {h g x}, h.relocated? op = some g → Located h s x → Located g t x

private theorem following (loc : h.after? op ok = some g) (before : Located h s y)
    (keep : Unchanged op ok s t) (move : Relocation op s t) : Located g t y := by
  unfold Holder.after? at loc
  split at loc
  · rename_i kept
    cases loc
    exact intact before (keep _ kept)
  · split at loc
    · exact move loc before
    · contradiction

private theorem payload (there : h.payload? op ok = some g) (before : Located h s y) (source : ViaLoan x y)
    (keep : Unchanged op ok s t) (move : Relocation op s t) (return_ : RestoreLoan op s t) :
    ∃ z, Located g t z ∧ ViaLoan x z := by
  unfold Holder.payload? at there
  split at there
  · split at there
    · rename_i exact_
      cases there
      cases beq_iff_eq.mp exact_
      exact return_ rfl before source
    · exact ⟨_,following there before keep move,source⟩
  · exact ⟨_,following there before keep move,source⟩

private def Tracks (v : Option Vacancy) (s : Frame) :=
  ∀ w, v = some w → Available w.table w.index s.slots ∧ Known w s

private theorem intersect {old new_} {s : Frame} (ok : join old new_ == old) (valid : Tracks new_ s) : Tracks old s := by
  intro x hit
  have found := (beq_iff_eq.mp ok).trans hit
  cases hit
  cases new_ with
  | none => contradiction
  | some v =>
    simp [join,guard] at found
    split at found <;> try contradiction
    rename_i agree
    obtain ⟨avail,root,original,marks⟩ := valid v rfl
    refine ⟨by simpa [agree.1,agree.2] using avail,root,original,?_⟩
    have same := congrArg Vacancy.origins (Option.some.inj found)
    intro j h val placed src
    rw [←same] at placed
    exact marks j h val (shared_origin placed) src

private theorem retained (old : Tracks v ⟨s,origin⟩)
    (keep : Unchanged op ok s t) (move : Relocation op s t) (return_ : RestoreLoan op s t) :
    Tracks (kept? op ok v) ⟨t,origin⟩ := by
  intro w hit
  obtain ⟨a,found,rest⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,guarded,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨_,there,eq⟩ := Option.bind_eq_some.mp rest
  have held : stableIndex a.index op ok := by simpa [guard] using guarded
  cases eq
  obtain ⟨⟨pos,count,cells,read,holder,vacancy⟩,original,remember,marks⟩ := old a found
  refine ⟨⟨pos,count,cells,(unchangedWord held keep).trans read,following there holder keep move,vacancy⟩,original,remember,?_⟩
  intro j h val placed src
  simp only [project_eq,Array.getElem?_map] at placed
  cases old_ : a.origins[j]?.join with
  | none =>
    cases some_ : a.origins[j]? <;> simp_all
  | some g =>
    have loc : g.payload? op ok = some h := by
      cases has : a.origins[j]? <;> simp_all
    obtain ⟨y,outer,via⟩ := marks j g val old_ src
    exact payload loc outer via keep move return_

private theorem issued (old : Tracks v ⟨s,origin⟩) (ran : runOp policy s m op = .ok out) :
    Tracks (next width op out.ok v) ⟨out.slots,(removed? s op).or origin⟩ := by
  have pass := retained old (op := op) (ok := out.ok) (fun _ h => CallFrame.primitive_frame ran h)
    (fun h x => relocated ran h x) (returnsLoan ran)
  unfold removed? next
  split
  · rename_i success
    split
    · rename_i table idx elem
      split
      · rename_i guarded
        obtain ⟨apart,stable⟩ := Bool.and_eq_true_iff.mp guarded
        intro w hit
        cases hit
        have claim := removed ran
        simp only [success,↓reduceIte] at claim
        obtain ⟨root,source,at_⟩ := claim
        refine ⟨nowVacant ran success (by simpa using apart) (by simpa [success] using stable),root,?_,captured at_⟩
        change (removed? s (.stake table idx elem)).or origin = some root
        simp [source]
      · intro _ hit; contradiction
    · rename_i other
      split
      · exact (other _ _ _ rfl).elim
      · exact pass
  · rename_i fail
    split
    · rename_i table idx elem
      have claim := removed ran
      rw [if_neg fail] at claim
      change Tracks _ ⟨_,(removed? s (.stake table idx elem)).or origin⟩
      rw [claim]
      exact pass
    · exact pass

private def Foreign : Op → Bool
  | .stake .. | .pack .. | .unpack .. | .returnOctets .. => false
  | _ => true

private theorem foreign (old : Tracks v ⟨s,origin⟩) (kind : Foreign op) (keep : Unchanged op ok s t) :
    Tracks (next width op ok v) ⟨t,(removed? s op).or origin⟩ := by
  have pass : Tracks (kept? op ok v) ⟨t,origin⟩ := retained old keep (by
    intro h g x place
    unfold Holder.relocated? at place
    split at place <;> contradiction)
    (by intro _ _ _ _ _ eq; cases eq; contradiction)
  have absent : removed? s op = none := by unfold removed?; split <;> first | contradiction | rfl
  rw [absent]
  unfold next
  split
  · split <;> first | contradiction | exact pass
  · exact pass

private theorem sent {q : CheckedProc} {pc : Nat}
    (here : q.code[pc]? = some (.step op y n)) (possible : ok = true ∨ refuses op)
    (valid : Tracks (next width op ok v) t) :
    ∃ w, ((if ok then y else n),w) ∈ edges q width pc v ∧ Tracks w t := by
  refine ⟨_,?_,valid⟩
  cases ok <;> simp_all [edges]
  split <;> simp

private theorem travelled {s t : Frame} (old : Tracks v s) (ran : TakenStep q policy i s j t) :
    ∃ w, (j,w) ∈ edges q width i v ∧ Tracks w t := by
  obtain ⟨before,origin⟩ := s
  obtain ⟨after,remember⟩ := t
  obtain ⟨move,rfl⟩ := ran
  cases move with
  | jump at_ => exact ⟨v,by simp [edges,at_],by simpa [Frame.advance,at_] using old⟩
  | op at_ raw =>
    rw [at_]
    exact sent at_ ((CallFrame.ordinary raw).imp_right fun r => by simp [refuses,r]) (issued old raw)
  | denied at_ why =>
    rw [at_]
    exact sent (ok := false) at_ (.inr (by simp [refuses,CallFrame.denied why]))
      (foreign old (by cases why <;> rfl) (fun _ _ => rfl))
  | windowRefused at_ =>
    rw [at_]
    exact sent (ok := false) at_ (.inr rfl) (foreign old rfl (fun _ _ => rfl))
  | scheduled at_ event =>
    rw [at_]
    exact sent at_ ((CallFrame.scheduled event).imp_right fun r => by simp [refuses,r])
      (foreign old (by cases event <;> rfl) (fun _ h => CallFrame.scheduled_frame event h))
  | call at_ ok _ =>
    rw [at_]
    exact sent (ok := ok) at_ (.inr rfl) (foreign old rfl returns)

private theorem selectFact (seen : Analysis.Visit (TakenStep p policy) ⟨start,none⟩ i ⟨s,origin⟩)
    (here : p.code[i]? = some (.step (.sput table idx elem) y n))
    (site : (sites p width)[i]?.join = some action) :
    Available ⟨table,[]⟩ idx s ∧ Known action ⟨s,origin⟩ := by
  unfold sites at site
  split at site <;> try simp at site
  split at site <;> try simp at site
  rename_i facts solved
  obtain ⟨v,found,valid⟩ := Analysis.facts_on_visit (meaning := Tracks) solved (by intro _ hit; contradiction)
    intersect travelled seen
  simp only [Array.getElem?_mapIdx,here] at site
  change choose (.step (.sput table idx elem) y n) facts[i]?.join.join = some action at site
  change facts[i]?.join = some v at found
  rw [found] at site
  cases v with
  | none => contradiction
  | some f =>
    simp [choose,Option.filter] at site
    obtain ⟨⟨same,key⟩,rfl⟩ := site
    simpa [same,key] using valid _ rfl

/-- Replacing a tested put by unconditional insertion preserves its
    successful edge on every raw execution that reaches the selected PC. -/
theorem selected (seen : Analysis.Visit (RawStep p policy) start i s)
    (here : p.code[i]? = some (.step (.sput table idx elem) y n))
    (site : (sites p width)[i]?.join = some action)
    (ran : runOp policy s m (.sput table idx elem) = .ok out) : out.ok := by
  obtain ⟨_,trace⟩ := traced seen
  exact puts (selectFact trace here site).1 ran

/-- At a selected put, every omitted transfer carries the very projection
    retrieved by the last successful take, up to returned octet loans. -/
theorem projection (seen : Analysis.Visit (TakenStep p policy) ⟨start,none⟩ i ⟨s,origin⟩)
    (here : p.code[i]? = some (.step (.sput table idx elem) y n))
    (site : (sites p width)[i]?.join = some action)
    (live : liveAt s elem = .ok current) :
    ∃ original, origin = some original ∧ ∀ j x, action.resident elem j → part original j = some x →
      ∃ z, part current j = some z ∧ ViaLoan x z := by
  obtain ⟨original,stored,marks⟩ := (selectFact seen here site).2
  refine ⟨original,stored,?_⟩
  intro j x stay pos
  obtain ⟨z,where_,loan⟩ := marks j (Holder.part elem j) x (beq_iff_eq.mp stay) pos
  refine ⟨z,?_,loan⟩
  cases j <;> exact where_ current live

end Vive.Core.SlotRestore
