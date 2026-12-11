-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Core.Optimize.Loops.Storage.CursorProof
import Vive.Core.Optimize.Loops.Storage.Carry

namespace Vive.Core.Loops.Storage.Cursor
open Reference Analysis.Reachable

variable {q : Probe} {a : Storage q.schema}

def Carry.Holds (q : Probe) (mask index : UInt64) (s : Slots) : Carry → Prop
  | .lost => True
  | .index => readArg s (.reg q.index) = .ok index
  | .address => readArg s (.reg q.predecessor) = .ok (mask + 1 + index)

private theorem total (enough : q.predecessor < s.size) (facts : Valid a width fs s)
    (hit : Carry.sum q fs op) (k : readArg s (.reg q.index) = .ok i)
    (raw : runOp policy s m op = .ok out) :
    readArg out.slots (.reg q.predecessor) = .ok (a.mask + 1 + i) := by
  unfold Carry.sum at hit
  split at hit <;> try contradiction
  rename_i d x y
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  obtain ⟨rfl,xy⟩ := hit
  have heads {arg} (at_ : fs.arg .heads arg) : readArg s arg = .ok (a.mask+1) := by
    obtain ⟨_,read,rfl⟩ := facts.arg at_
    exact read
  obtain ⟨u,l,more⟩ := Result.bind_ok raw
  obtain ⟨v,r,done⟩ := Result.bind_ok more
  cases done
  have eq : u + v = a.mask + 1 + i := by
    rcases xy with ⟨left,rfl⟩ | ⟨right,rfl⟩
    · rw [heads left] at l; rw [k] at r
      cases l; cases r; rfl
    · rw [heads right] at r; rw [k] at l
      cases l; cases r; exact UInt64.add_comm ..
  simp only [readArg,liveAt_set_self enough]
  exact congrArg Except.ok eq

private theorem advance (saved : Carry.Holds q mask i s mark)
    (write : ∀ ds, ScalarInputs.written ok op = some ds → ∀ j, j ∉ ds → t[j]? = s[j]?)
    (added : Carry.sum q fs op → Carry.Holds q mask i s .index → Carry.Holds q mask i t .address) :
    Carry.Holds q mask i t (mark.advance q fs ok op) := by
  unfold Carry.advance
  split
  · rename_i valid
    obtain ⟨h,hit⟩ := Bool.and_eq_true_iff.mp valid
    cases beq_iff_eq.mp h
    exact added hit saved
  split
  · rename_i kept
    cases seen : ScalarInputs.written ok op <;> simp [seen] at kept
    have same := readArg_reg_congr (write _ seen _ kept)
    cases mark <;> first | exact same.trans saved | trivial
  · trivial

/-- A segment starts immediately after the successful borrow and
    ends no later than the next directory read. -/
inductive Segment (p : CheckedProc) (policy : RunPolicy) (stop start : Nat) (initial : Slots) :
    Nat → Slots → Prop where
  | first : Segment p policy stop start initial start initial
  | next : Segment p policy stop start initial pc s → pc ≠ stop →
      RawStep p policy pc s dst t → Segment p policy stop start initial dst t

private theorem step (h : RawStep p policy pc s dst t) (go : pc ≠ q.metadata)
    (room : q.predecessor < p.decl.slots.length)
    (facts : Valid a p.decl.slots.length ((rows[pc]?).join.getD []) s)
    (prior : Reach roots (Carry.edges p q rows) (pc,k)) (known : Carry.Holds q a.mask i s k) :
    ∃ k', Reach roots (Carry.edges p q rows) (dst,k') ∧ Carry.Holds q a.mask i t k' := by
  let fs := (rows[pc]?).join.getD []
  have follow {ins yes no} (site : p.code[pc]? = some (.step ins yes no)) (ok : Bool) :
      Reach roots (Carry.edges p q rows) ((if ok then yes else no),k.advance q fs ok ins) := by
    apply Reach.step prior (show Carry.edges p q rows (pc,k) =
      .ok [(yes,k.advance q fs true ins),(no,k.advance q fs false ins)] by simp [Carry.edges,go,site,fs])
    cases ok <;> simp
  cases h with
  | jump site =>
    exact ⟨k,.step prior (show Carry.edges p q rows (pc,k) = .ok [(dst,k)] by simp [Carry.edges,go,site]) (by simp),known⟩
  | op site raw =>
    exact ⟨_,follow site _,advance known (fun _ => ScalarInputs.reference_writes raw)
      (fun sum cur => total (Nat.lt_of_lt_of_le room facts.1) facts sum cur raw)⟩
  | call site ok returned =>
    refine ⟨_,follow site ok,advance known ?_ (by intro bad; contradiction)⟩
    intro ds eq j outside
    cases eq
    exact Range.call_other _ _ _ j outside
  | windowRefused site =>
    exact ⟨_,follow site false,advance known (fun _ _ _ _ => rfl) (by intro bad; contradiction)⟩
  | denied site why =>
    exact ⟨_,follow site false,advance known (fun _ _ _ _ => rfl) (by cases why <;> intro bad <;> contradiction)⟩
  | scheduled site event =>
    refine ⟨_,follow site _,advance known ?_ ?_⟩
    · cases event <;> intro _ eq <;> first | contradiction | exact fun _ _ => rfl
    · cases event <;> intro bad <;> contradiction

private theorem Segment.carry {first : Nat} (seg : Segment p policy q.metadata first u dst t)
    (gate : a.gate) (root : a.has start q.root .root) (size : p.decl.slots.length ≤ start.size)
    (reach : Analysis.Visit (RawStep p policy) start first u) (index : Carry.Holds q a.mask i u .index)
    (table : solve p q = some rows) (room : q.predecessor < p.decl.slots.length) :
    Analysis.Visit (RawStep p policy) start dst t ∧
      ∃ k, Reach [(first,Carry.index)] (Carry.edges p q rows) (dst,k) ∧ Carry.Holds q a.mask i t k := by
  induction seg with
  | first => exact ⟨reach,.index,.root (by simp),index⟩
  | next _ cont raw ih =>
    obtain ⟨visited,k,here,held⟩ := ih
    obtain ⟨fs,get,valid⟩ := on_path gate size root visited table
    exact ⟨.next visited raw,step raw cont room (by rw [get]; exact valid) here held⟩

/-- Even a malformed chain cannot make the speculative read unsafe.
    Success of the current cell test supplies the missing bound. If
    control reaches the next read, it observes this same immutable word. -/
theorem read_ahead (checked_ : checked p q links) (carried : carries p q)
    (gate : a.gate) (size : p.decl.slots.length ≤ start.size) (root : a.has start q.root .root)
    (visit : Analysis.Visit (RawStep p policy) start q.cell s)
    (take : p.code[q.cell]? = some (.step (.borrowCell d v (.reg i)) yes no))
    (raw : runOp policy s mem (.borrowCell d v (.reg i)) = .ok out) (success : out.ok)
    (read : p.code[q.metadata]? = some (.step (.load dst owner (.reg j)) y n)) :
    a.has s q.root .root ∧ ∃ k w, readArg s (.reg i) = .ok k ∧
      (a.mask+1+k).toNat < a.words.size ∧ a.words[(a.mask+1+k).toNat]? = some w ∧
      ∀ t m, Segment p policy q.metadata yes out.slots q.metadata t →
        runOp policy t m (.load dst owner (.reg j)) = .ok ⟨true,t.set! dst (some (.word w)),m⟩ := by
  unfold carries at carried
  cases table : solve p q <;> simp only [table,Option.any_none,Option.any_some] at carried
  · contradiction
  rename_i rows
  obtain ⟨fs,get,valid⟩ := on_path gate size root visit table
  simp only [queued,take,read,get,Option.getD_some,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at carried
  obtain ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,distinct⟩,room⟩,rooted⟩,cells⟩,paths⟩ := carried
  have store : liveAt s v = .ok (.reference (.indexed a.count a.cells)) := valid.2 _ _ (of_decide_eq_true cells)
  have reached : Analysis.Visit (RawStep p policy) start yes out.slots := by
    simpa [success] using visit.next (.op take raw)
  obtain ⟨k,index,_⟩ := Result.bind_ok raw
  cases found : a.cells[k.toNat]?.bind id <;>
    simp [runOp,index,store,found,bind,pure,Except.bind,Except.pure] at raw
  · cases raw; contradiction
  cases raw
  have after (cell) : Carry.Holds q a.mask k (s.set! d (some (.reference cell))) .index :=
    (readArg_reg_congr (Range.set_other d _ q.index (by simp [Ne.symm distinct]))).trans index
  have inside : k.toNat < a.cells.size := by
    obtain ⟨_,hit,_⟩ := Option.bind_eq_some.mp found
    exact (Array.getElem?_eq_some_iff.mp hit).1
  have addr : (a.mask+1+k).toNat < a.words.size := by
    rw [Directory.cursor_address a.mask k inside (by unfold Storage.gate at gate; omega)]
    unfold Storage.gate at gate
    omega
  refine ⟨valid.2 _ _ (of_decide_eq_true rooted),k,a.words[(a.mask+1+k).toNat],index,addr,Array.getElem?_eq_getElem addr,?_⟩
  intro t m segment
  obtain ⟨arrival,tag,path,value⟩ := segment.carry gate root size reached (after _) table room
  cases solved : reachableFromRoots [(yes,Carry.index)] (Carry.edges p q rows) <;>
    simp only [solved,Except.toOption,Option.any_none,Option.any_some] at paths
  · contradiction
  have marked := List.all_eq_true.mp paths _ (((reachableFromRoots_exact solved).2.1 _).mpr path)
  have : tag = .address := by simpa using marked
  cases this
  obtain ⟨_,_,observed,_⟩ := read_at checked_ gate size root arrival read
  change readArg t (.reg q.predecessor) = .ok (a.mask+1+k) at value
  exact Directory.read_exact (Array.getElem?_eq_getElem addr) value observed

end Vive.Core.Loops.Storage.Cursor
