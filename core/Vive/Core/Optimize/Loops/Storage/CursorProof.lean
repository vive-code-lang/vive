-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.ReferenceFacts
import Vive.Core.Optimize.Loops.Storage.Reference
import Vive.Core.Optimize.Loops.Storage.Cursor
import Vive.Core.ScalarForwarding

namespace Vive.Core.Loops.Storage.Cursor
open Reference

/-- An observed instance of the exact three fields read by the gate. -/
structure Storage (schema : Schema) where
  record : List Value
  receipt : Nat
  words : Array UInt64
  count : Nat
  cells : Array (Option Value)
  mask : UInt64
  wordsAt : record[schema.words]? = some (.owner receipt words)
  cellsAt : record[schema.cells]? = some (.indexed count cells)
  maskAt : record[schema.mask]? = some (.word mask)

def Storage.gate (a : Storage schema) :=
  a.mask.toNat < a.words.size ∧ a.cells.size ≤ a.words.size - a.mask.toNat - 1 ∧ a.words.size ≤ UInt64.size

def Storage.link (a : Storage schema) (w : UInt64) :=
  ∃ i, Directory.Source (a.mask.toNat+1) a.cells i ∧ a.words[i]? = some w

def Storage.word (a : Storage schema) (w : UInt64) : Word → Prop
  | .mask => w = a.mask
  | .heads => w = a.mask + 1
  | .source => Directory.Source (a.mask.toNat+1) a.cells w.toNat
  | .link => a.link w
  | .nonzero => a.link w ∧ 0 < w.toNat
  | .index => ∃ link, a.link link ∧ 0 < link.toNat ∧ w = link - 1
  | .present => ∃ v, a.cells[w.toNat]?.join = some v

def Storage.has (a : Storage schema) (s : Slots) (i : Nat) : Role → Prop
  | .root => liveAt s i = .ok (.reference (.record a.record))
  | .words => liveAt s i = .ok (.reference (.owner a.receipt a.words))
  | .cells => liveAt s i = .ok (.reference (.indexed a.count a.cells))
  | .maskRef => liveAt s i = .ok (.reference (.word a.mask))
  | .word part => ∃ w, readArg s (.reg i) = .ok w ∧ a.word w part

def Valid (a : Storage schema) (len : Nat) (fs : Row) (s : Slots) :=
  len ≤ s.size ∧ ∀ i k, (i,k) ∈ fs → a.has s i k

theorem Valid.arg {arg : Arg} (v : Valid a len fs s) (found : fs.arg role arg) :
    ∃ w, readArg s arg = .ok w ∧ a.word w role := by
  cases arg with
  | lit => contradiction
  | reg i => exact v.2 _ _ (of_decide_eq_true found)

private theorem value (v : Valid a len fs s) (found : fs.arg role arg) (read : readArg s arg = .ok w) :
    a.word w role := by
  obtain ⟨_,seen,valid⟩ := v.arg found
  cases Except.ok.inj (read.symm.trans seen)
  exact valid

private theorem added (g : Storage.gate a) (v : Valid a len fs s) (result : addition fs i j = some k)
    (x : readArg s i = .ok l) (y : readArg s j = .ok r) : a.word (l + r) k := by
  unfold addition at result
  split at result
  · rename_i check
    obtain ⟨mask,unit⟩ := Bool.and_eq_true_iff.mp check
    have eq := value v mask x
    cases result; cases eq
    cases beq_iff_eq.mp unit; cases y
    rfl
  · split at result <;> try contradiction
    rename_i check
    obtain ⟨heads,live⟩ := Bool.and_eq_true_iff.mp check
    have h := value v heads x
    obtain ⟨item,hit⟩ := value v live y
    have fits : r.toNat < a.cells.size := by
      by_cases inside : r.toNat < a.cells.size
      · exact inside
      rw [Array.getElem?_eq_none (by omega)] at hit
      cases hit
    cases result
    change Directory.Source _ _ (l+r).toNat
    change l = a.mask + 1 at h
    rw [h,Directory.cursor_address a.mask r fits (by unfold Storage.gate at g; omega)]
    exact .next hit

private theorem evaluated (g : Storage.gate a) (v : Valid a len fs s) (result : binary fs i j fn = some k)
    (x : readArg s i = .ok l) (y : readArg s j = .ok r) : a.word (fn.eval l r) k := by
  cases fn <;> try contradiction
  case add =>
    cases first : addition fs i j <;> simp [binary,first] at result
    · rw [IR.Bin.eval,UInt64.add_comm]
      exact added g v result y x
    · cases result
      exact added g v first x y
  case band =>
    simp only [binary] at result
    split at result <;> try contradiction
    rename_i masks
    cases result
    rcases Bool.or_eq_true_iff.mp masks with left | right
    · cases value v left x
      rw [IR.Bin.eval, UInt64.and_comm]
      exact Directory.masked_head r a.mask a.cells
    · cases value v right y
      exact Directory.masked_head l a.mask a.cells
  case sub =>
    simp only [binary] at result
    split at result <;> try contradiction
    rename_i check
    obtain ⟨src,unit⟩ := Bool.and_eq_true_iff.mp check
    cases beq_iff_eq.mp unit
    cases y; cases result
    have nz := value v src x
    exact ⟨_,nz.1,nz.2,rfl⟩

private theorem projectField (root : liveAt s i = .ok (.reference (.record fields)))
    (hit : fields[j]? = some v) : readPlace s i ⟨true,[j]⟩ = .ok v := by
  change ((liveAt s i >>= _) >>= _) = _
  rw [root]
  change ((match fields[j]? with | some x => pure x | _ => throw "reference: invalid field") >>= _) = Except.ok v
  rw [hit]; rfl

private theorem assigned {s : Slots} (inside : i < s.size) (w : UInt64) :
    readArg (s.set! i (some (.word w))) (.reg i) = .ok w := by
  simp only [readArg,liveAt_set_self inside]; rfl

private theorem borrowed {a : Storage schema} (v : Valid a len fs s) (root : fs.has src .root) (fit : d < len)
    (picked : field schema f = some role)
    (raw : runOp policy s m (.borrow d src ⟨true,[f]⟩) = .ok out) :
    Storage.has (schema := schema) a out.slots d role := by
  have addr := v.2 _ _ (of_decide_eq_true root)
  obtain ⟨_,found,done⟩ := Result.bind_ok raw
  cases done
  unfold field at picked
  split at picked
  · rename_i eq
    cases beq_iff_eq.mp eq; cases picked
    rw [projectField addr a.maskAt] at found
    cases found
    exact liveAt_set_self (Nat.lt_of_lt_of_le fit v.1) _
  · split at picked
    · rename_i eq
      cases beq_iff_eq.mp eq; cases picked
      rw [projectField addr a.wordsAt] at found
      cases found
      exact liveAt_set_self (Nat.lt_of_lt_of_le fit v.1) _
    · split at picked <;> try contradiction
      rename_i eq
      cases beq_iff_eq.mp eq; cases picked
      rw [projectField addr a.cellsAt] at found
      cases found
      exact liveAt_set_self (Nat.lt_of_lt_of_le fit v.1) _

private theorem projected {a : Storage schema} (read : readPlace s i path = .ok (.word a.mask)) (fit : d < s.size)
    (raw : runOp policy s m (.scalar d (.project i path)) = .ok out) : a.has out.slots d (.word .mask) := by
  simp [runOp,scalarResult,read,bind,Except.bind,pure,Except.pure] at raw
  cases raw
  exact ⟨_,assigned fit _,rfl⟩

private theorem issued {a : Storage schema} (g : a.gate) (v : Valid a len fs s)
    (raw : runOp policy s m op = .ok out) (fit : i < len) (claim : issue schema fs op out.ok = some (i,role)) :
    a.has out.slots i role := by
  have bound := Nat.lt_of_lt_of_le fit v.1
  cases op <;> try exact Option.noConfusion claim
  case borrow _ _ path =>
    rcases path with ⟨_ | _, _ | ⟨_,_ | _⟩⟩ <;> try exact Option.noConfusion claim
    dsimp only [issue] at claim
    split at claim <;> try contradiction
    rename_i root
    obtain ⟨k,picked,same⟩ := Option.map_eq_some'.mp claim
    cases same
    exact borrowed v root fit picked raw
  case scalar _ instr =>
    cases instr <;> try exact Option.noConfusion claim
    rename_i source path
    rcases path with ⟨_ | _, _ | ⟨_,_ | _⟩⟩ <;> try exact Option.noConfusion claim
    all_goals dsimp only [issue] at claim
    · split at claim <;> try contradiction
      rename_i mask
      cases claim
      apply projected _ bound raw
      have view := v.2 _ _ (of_decide_eq_true mask)
      change ((liveAt s _ >>= _) >>= _) = _
      rw [view]; rfl
    · split at claim <;> try contradiction
      rename_i check
      obtain ⟨root,eq⟩ := Bool.and_eq_true_iff.mp check
      cases beq_iff_eq.mp eq; cases claim
      exact projected (projectField (v.2 _ _ (of_decide_eq_true root)) a.maskAt) bound raw
  case bin =>
    dsimp only [issue] at claim
    obtain ⟨k,picked,same⟩ := Option.map_eq_some'.mp claim
    cases same
    obtain ⟨l,left,more⟩ := Result.bind_ok raw
    obtain ⟨r,right,done⟩ := Result.bind_ok more
    cases done
    exact ⟨_,assigned bound _,evaluated g v picked left right⟩
  case load d view arg =>
    cases success : out.ok <;> rw [success] at claim <;> try exact Option.noConfusion claim
    dsimp only [issue] at claim
    split at claim <;> try contradiction
    rename_i check
    cases claim
    obtain ⟨words_ ,cursor⟩ := Bool.and_eq_true_iff.mp check
    have store : liveAt s view = .ok (.reference (.owner _ _)) := v.2 _ _ (of_decide_eq_true words_)
    obtain ⟨idx,read,inside⟩ := v.arg cursor
    have room := inside.fits (words := a.words) (by unfold Storage.gate at g; omega)
    rw [Directory.read_exact (Array.getElem?_eq_getElem room) read store] at raw
    cases raw
    exact ⟨_,assigned bound _,idx.toNat,inside,Array.getElem?_eq_getElem room⟩
  case cmp fn x y =>
    cases fn <;> try exact Option.noConfusion claim
    cases failed : out.ok <;> rw [failed] at claim <;> try exact Option.noConfusion claim
    all_goals cases x <;> cases y <;> try exact Option.noConfusion claim
    all_goals
      dsimp only [issue] at claim
      split at claim <;> try contradiction
      rename_i check
      cases claim
      obtain ⟨zero,link⟩ := Bool.and_eq_true_iff.mp check
      cases beq_iff_eq.mp zero
      obtain ⟨w,read,hit⟩ := v.2 _ _ (of_decide_eq_true link)
      have lit : readArg s (.lit 0) = .ok 0 := rfl
      simp [runOp,read,lit,bind,pure,Except.bind,Except.pure] at raw
      cases raw
      have ne : w ≠ 0 := by intro e; simp [IR.Cmp.eval,e] at failed
      exact ⟨w,read,hit,Nat.pos_of_ne_zero (fun e => ne (UInt64.toNat_inj.mp e))⟩
  case borrowCell d view arg =>
    cases arg <;> try exact Option.noConfusion claim
    rename_i idx
    cases success : out.ok <;> rw [success] at claim <;> try exact Option.noConfusion claim
    dsimp only [issue] at claim
    split at claim <;> try contradiction
    rename_i check
    cases claim
    obtain ⟨apart,cells⟩ := Bool.and_eq_true_iff.mp check
    have store : liveAt s view = .ok (.reference (.indexed _ _)) := v.2 _ _ (of_decide_eq_true cells)
    obtain ⟨k,read,_⟩ := Result.bind_ok raw
    cases hit : a.cells[k.toNat]?.bind id <;>
      simp [runOp,read,store,hit,bind,pure,Except.bind,Except.pure] at raw
    · cases raw; contradiction
    · cases raw
      exact ⟨k, (readArg_reg_congr (Range.set_other _ _ _ (by simp [Ne.symm (bne_iff_ne.mp apart)]))).trans read,_,hit⟩

private theorem held {a : Storage schema} (fit : a.has s i k) (same : t[i]? = s[i]?) : a.has t i k := by
  have eq : liveAt t i = liveAt s i := by simp only [liveAt,same]
  cases k <;> simpa only [Storage.has,eq,readArg_reg_congr same] using fit

private theorem next {a : Storage schema} (v : Valid a len fs s) (size : t.size = s.size)
    (preserved : ∀ ds, ScalarInputs.written ok op = some ds → ∀ i, i ∉ ds → t[i]? = s[i]?)
    (earned : ∀ i k, i < len → issue schema fs op ok = some (i,k) → a.has t i k) :
    Valid a len (transfer schema len fs ok op) t := by
  refine ⟨size.symm ▸ v.1,?_⟩
  intro i k member
  have kept (member_ : (i,k) ∈ (ScalarInputs.written ok op).elim [] (fun ds => fs.filter fun a => !ds.contains a.1)) :
      a.has t i k := by
    cases hit : ScalarInputs.written ok op <;> simp [hit] at member_
    exact held (v.2 _ _ member_.1) (preserved _ hit i member_.2)
  unfold transfer at member
  split at member
  · rename_i f selected
    split at member
    · rename_i fit
      rcases List.mem_cons.mp member with rfl | rest
      · exact earned _ _ fit selected
      · exact kept (List.mem_filter.mp rest).1
    · exact kept member
  · exact kept member

private theorem step_mem {ok : Bool} (site : p.code[pc]? = some (.step op yes no)) :
    ((if ok then yes else no),transfer q.schema p.decl.slots.length fs ok op) ∈ edges p q pc fs := by
  cases ok <;> simp [edges,site]

private theorem advanced {q : Probe} {a : Storage q.schema} (g : a.gate)
    (fits : Valid a p.decl.slots.length fs s) (edge : RawStep p policy pc s dst t) :
    ∃ out, (dst,out) ∈ edges p q pc fs ∧ Valid a p.decl.slots.length out t := by
  cases edge with
  | jump site => exact ⟨fs,by simp [edges,site],fits⟩
  | op site raw =>
    exact ⟨_,step_mem site,next fits (run_size raw) (fun _ => ScalarInputs.reference_writes raw)
      (fun _ _ => issued g fits raw)⟩
  | scheduled site event =>
    refine ⟨_,step_mem site,next fits event.size ?_ ?_⟩
    · cases event <;> intro _ hit <;> first | contradiction | exact fun _ _ => rfl
    · cases event <;> intro _ _ _ h <;> contradiction
  | denied site why =>
    refine ⟨_,step_mem (ok := false) site,next fits rfl (fun _ _ _ _ => rfl) ?_⟩
    cases why <;> intro _ _ _ h <;> contradiction
  | windowRefused site =>
    exact ⟨_,step_mem (ok := false) site,next fits rfl (fun _ _ _ _ => rfl) (by intro _ _ _ h; contradiction)⟩
  | call site _ _ =>
    refine ⟨_,step_mem site,next fits (by simp [restoreArgs_size,moveArgs_size]) ?_ (by intro _ _ _ h; contradiction)⟩
    intro ds eq i away
    cases eq
    exact Range.call_other _ _ _ i away

theorem on_path {q : Probe} {a : Storage q.schema} (g : a.gate)
    (shape : p.decl.slots.length ≤ start.size) (root : a.has start q.root .root)
    (path : Analysis.Visit (RawStep p policy) start pc t) (table : solve p q = some rows) :
    ∃ fs, (rows[pc]?).join = some fs ∧ Valid a p.decl.slots.length fs t := by
  have first : Valid a p.decl.slots.length [(q.root,.root)] start := ⟨shape,by simpa using root⟩
  apply Analysis.facts_on_visit table first _ (advanced g) path
  intro old offered s eq held_
  refine ⟨held_.1,?_⟩
  intro i k used
  rw [← beq_iff_eq.mp eq] at used
  exact held_.2 i k (Analysis.FactRules.mem_right used)

theorem read_at {q : Probe} {a : Storage q.schema} (cert : checked p q links)
    (g : a.gate) (shape : p.decl.slots.length ≤ start.size) (root : a.has start q.root .root)
    (path : Analysis.Visit (RawStep p policy) start q.metadata t)
    (site : p.code[q.metadata]? = some (.step (.load d v i) yes no)) :
    ∃ k, readArg t i = .ok k ∧ liveAt t v = .ok (.reference (.owner a.receipt a.words)) ∧
      Directory.Source (a.mask.toNat + 1) a.cells k.toNat := by
  cases found : solve p q with
  | none => simp [checked,found] at cert
  | some rows =>
    obtain ⟨fs,hit,fit⟩ := on_path g shape root path found
    simp only [checked,found,Option.any_some,Bool.and_eq_true,hit,site] at cert
    obtain ⟨words_,cursor⟩ := Bool.and_eq_true_iff.mp cert.1
    obtain ⟨k,read,within⟩ := fit.arg cursor
    exact ⟨k,read,fit.2 _ _ (of_decide_eq_true words_),within⟩

theorem borrow_at {q : Probe} {a : Storage q.schema} (cert : checked p q true)
    (g : a.gate) (shape : p.decl.slots.length ≤ start.size) (root : a.has start q.root .root)
    (path : Analysis.Visit (RawStep p policy) start q.cell t)
    (site : p.code[q.cell]? = some (.step (.borrowCell d v i) yes no)) :
    ∃ link, readArg t i = .ok (link-1) ∧ liveAt t v = .ok (.reference (.indexed a.count a.cells)) ∧
      a.link link ∧ 0 < link.toNat := by
  cases found : solve p q with
  | none => simp [checked,found] at cert
  | some rows =>
    obtain ⟨fs,hit,fit⟩ := on_path g shape root path found
    simp only [checked,found,Option.any_some,Bool.and_eq_true,Bool.not_true,Bool.false_or,hit,site] at cert
    obtain ⟨cells,index⟩ := Bool.and_eq_true_iff.mp cert.2
    obtain ⟨k,read,link,source,valid,rfl⟩ := fit.arg index
    exact ⟨link,read,fit.2 _ _ (of_decide_eq_true cells),source,valid⟩

end Vive.Core.Loops.Storage.Cursor
