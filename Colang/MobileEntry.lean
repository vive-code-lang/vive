import Colang.Mobile
import Colang.Link
import Colang.System

/-! At the entry boundary the caller moves a real System bank into the
    owning channel. The remaining System slots stay available to both halves
    of a linked program. Their bank names remain disjoint from the mobile bank
    even while the workers recurse, allocate, move, and fork. -/
namespace Colang.Mobile.Entry

open Channel (Rights)
open System (Word Row)
open Language

/-- Remove the existing owner from the caller's local inventory. The remaining
    slots retain their order. Only this channel retains the original row. -/
def takeBank (heap : System.State) (slot : Nat) : Option (System.State × Store) := do
  let row ← heap[slot]?
  let .owner 0 _ := row.val | none
  if row.next = 1 then return (heap.eraseIdx slot, fromRow row) else none

private theorem erase_perm (hit : xs[i]? = some a) : (a :: xs.eraseIdx i).Perm xs := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons head tail ih =>
    cases i with
    | zero =>
      obtain rfl : head = a := by simpa using hit
      exact .refl _
    | succ i =>
      exact (List.Perm.swap _ _ _).trans ((ih (by simpa using hit)).cons head)

theorem partition_heap (rep : System.Rep d t x) (hit : x[i]? = some r) :
    System.Rep (System.banks (x.eraseIdx i)) (t.eraseIdx i) (x.eraseIdx i) ∧
    r.bank ∉ System.banks (x.eraseIdx i) ∧ (r.bank :: System.banks (x.eraseIdx i)).Perm d := by
  have pm : (r.bank :: System.banks (x.eraseIdx i)).Perm d :=
    ((erase_perm hit).map Row.bank).trans rep.bankPerm
  have unique := List.nodup_cons.mp (pm.nodup_iff.mpr rep.unique)
  refine ⟨⟨?_, .refl _, unique.2, fun a mem => rep.accounted a ((List.eraseIdx_sublist x i).subset mem)⟩,
    unique.1, pm⟩
  simp [← rep.typed, System.shape, List.eraseIdx_eq_take_drop_succ]

abbrev Ctx := System.Ctx × Mobile.Ctx
abbrev Local := System.State × Word
abbrev Cut := System.Cut × Rights
abbrev Shared := Unit × Store
abbrev Domain := List Nat × Rights
inductive Op where
  | system (op : System.Op)
  | mobile (op : Mobile.Op)
  | saveWord (dst : Nat)
  deriving Repr

private abbrev baseRules (n : Nat) := Link.rules System.rules (Mobile.rules n)
private abbrev baseRuntime := Link.runtime System.runtime Mobile.runtime

/-- `saveWord` moves the current scalar register into an ordinary writable
    systems slot. The same procedure can then use it in arithmetic or stores. -/
def rules (n : Nat) : Rules Ctx Op Cut where
  split := (baseRules n).split
  join := (baseRules n).join
  fits := (baseRules n).fits
  prim
    | .system op, t => (baseRules n).prim (.inl op) t
    | .mobile op, t => (baseRules n).prim (.inr op) t
    | .saveWord i, (t,c) => if System.writable t i then some (some (t.set i .word,c),none) else none

def runtime : Runtime Local Op Cut (Bool × Bool) Shared where
  split := baseRuntime.split
  join := baseRuntime.join
  prim
    | .system op, x, g, e => baseRuntime.prim (.inl op) x g e
    | .mobile op, x, g, e => baseRuntime.prim (.inr op) x g e
    | .saveWord i, (heap, register), g, _ => some (.next true (System.putWord heap i register, register) g)

abbrev model (bank n : Nat) := Link.model System.model (Mobile.model bank n)

theorem laws (bank n : Nat) : Laws (rules n) runtime (model bank n) := by
  have base := Link.laws System.laws (Mobile.laws bank n)
  refine ⟨base.widen,base.refl,base.stable,base.descend,base.left,base.right,?_,base.partition,base.recombine⟩
  intro op ⟨t,c⟩ outs ⟨d,domain⟩ ⟨heap,w⟩ ⟨g,ch⟩ ⟨e,io⟩ ok rep world
  cases op with
  | system op =>
    exact base.primitive (op := .inl op) (t := (t,c)) (d := (d,domain)) (x := (heap,w))
      (g := (g,ch)) (e := (e,io)) ok rep world
  | mobile op =>
    exact base.primitive (op := .inr op) (t := (t,c)) (d := (d,domain)) (x := (heap,w))
      (g := (g,ch)) (e := (e,io)) ok rep world
  | saveWord i =>
    obtain ⟨slot, rfl⟩ : System.writable t i = true ∧ (some (t.set i .word,c), none) = outs := by
      simpa [rules] using ok
    exact .inr ⟨true,_,_,_,rfl,rfl,⟨rep.1.setWord slot w,rep.2⟩,world,base.refl _ _⟩

/-- Includes suspended frames and finished workers waiting at a join. -/
def locals : Machine Local Cut → List Row
  | .active _ _ x | .returned _ x => x.1
  | .calling _ _ _ _ saved callee => locals callee ++ saved.1
  | .joining _ _ _ _ l r => locals l ++ locals r

private theorem local_names {p : Program Ctx Op Cut} {d : Domain}
    (typed : Typed (rules n) (model bank n) p d g exits m) :
    (System.banks (locals m)).Perm d.1 := by
  induction typed with
  | active _ _ fit => exact fit.1.bankPerm
  | returned fit => exact fit.1.bankPerm
  | weaken _ _ ih => exact ih
  | calling _ family rep _ _ ih =>
    simpa [locals, System.banks] using (ih.append rep.1.bankPerm).trans family.1.1.symm
  | joining _ family _ _ _ il ir =>
    simpa [locals, System.banks] using (il.append ir).trans family.1.1.symm

/-- A source heap can contain other live banks. The selected bank moves into
    the channel; no local slot or saved frame can subsequently contain its
    name, on any interleaving of ordinary System and mobile instructions. -/
theorem checked_from_slot {heap : System.State} {t : System.Ctx} (rep : System.Rep d t heap)
    (hit : heap[i]? = some r) (live : r.val = .owner 0 cells) (next : r.next = 1)
    (p : Program Ctx Op Cut) (x : Word) (checked : Language.check (rules cells.size) p = true)
    (found : p[f]? = some proc) (entry : proc.entry = (t.eraseIdx i, ⟨.both, .sender⟩))
    (exits : ∀ b, (pick proc.exits b).2 = {}) (turns : List (Turn (Bool × Bool))) :
    ∃ heap' start m g, takeBank heap i = some (heap', start) ∧ start.row = r ∧
      Language.run runtime (erase p) (.active f 0 (heap', x)) ((), start) turns = some (m, g) ∧
      Valid r.bank cells.size g.2 ∧ g.2.row.bank ∉ System.banks (locals m) ∧
      ∀ b y, m.result? = some (b,y) → g.2.ends = {} ∧ g.2.place = .retired ∧ g.2.row.receipts = [0] := by
  obtain ⟨rest, disjoint, _⟩ := partition_heap rep hit
  have attached : Fits .both (⟨.both,.sender⟩ : Mobile.Ctx) (fromRow r) := rfl
  have initial : (model r.bank cells.size).rep (System.banks (heap.eraseIdx i), Rights.both)
      proc.entry (heap.eraseIdx i, x) ((), fromRow r) := by rw [entry]; exact ⟨rest, attached⟩
  have wf := fromRow_valid r (rep.rowAccounted hit) next live
  obtain ⟨m, g, ran, typed, valid, returned⟩ := Language.checked_run (laws r.bank cells.size)
    checked found initial ⟨trivial, wf⟩ turns
  refine ⟨_, _, m, g, by simp [takeBank, hit, next, live], rfl, ran, valid.2, ?_, ?_⟩
  · rw [valid.2.bankId]
    exact fun mem => disjoint ((local_names typed).mem_iff.mp mem)
  · intro b y done
    have empty := (returned b y done).2
    change Fits .both (pick proc.exits b).2 g.2 at empty
    rw [exits] at empty
    exact closed_store empty valid.2

namespace Examples

private def liveTx : Mobile.Ctx := ⟨.sender, .sender⟩
private def txOnly : Mobile.Ctx := ⟨.sender, {}⟩
private def liveRx : Mobile.Ctx := ⟨.receiver, .receiver⟩
private def rxOnly : Mobile.Ctx := ⟨.receiver, {}⟩

private def sender : Proc Ctx Op Cut where
  entry := ([.vacant], liveTx)
  exits := (([.word], {}), ([.word], {}))
  blocks := [
    (([.vacant], liveTx), .prim (.system (.set 0 (.lit 9))) 1 1),
    (([.word], liveTx), .prim (.mobile (.read .tx 0)) 2 2),
    (([.word], liveTx), .prim (.mobile (.write .tx 0 1)) 3 3),
    (([.word], liveTx), .prim (.mobile .send) 4 6),
    (([.word], txOnly), .prim (.mobile (.close .tx)) 5 5), (([.word], {}), .ret true),
    (([.word], liveTx), .prim (.mobile (.close .tx)) 7 7), (([.word], {}), .ret false)]

private def receiver : Proc Ctx Op Cut where
  entry := ([.vacant], rxOnly)
  exits := (([.word], {}), ([.word], {}))
  blocks := [
    (([.vacant], rxOnly), .prim (.mobile .recv) 1 7),
    (([.vacant], liveRx), .prim (.mobile (.read .rx 0)) 2 2),
    (([.vacant], liveRx), .prim (.mobile (.write .rx 0 31)) 3 3),
    (([.vacant], liveRx), .prim (.mobile (.read .rx 0)) 4 4),
    (([.vacant], liveRx), .prim (.saveWord 0) 5 5),
    (([.word], liveRx), .prim (.mobile (.close .rx)) 6 6), (([.word], {}), .ret true),
    (([.vacant], rxOnly), .prim (.saveWord 0) 8 8),
    (([.word], rxOnly), .prim (.mobile (.close .rx)) 9 9), (([.word], {}), .ret false)]

private def parent : Proc Ctx Op Cut where
  entry := ([.vacant, .vacant], ⟨.both, .sender⟩)
  exits := (([.word, .word], {}), ([.word, .word], {}))
  blocks := [(([.vacant, .vacant], ⟨.both, .sender⟩), .fork (1, .sender) 1 2 1 3),
    (([.word, .word], {}), .prim (.system (.bin .add 0 (.reg 0) (.reg 1))) 2 2),
    (([.word, .word], {}), .ret true), (([.word, .word], {}), .ret false)]

def bufferJob : Program Ctx Op Cut := [parent, sender, receiver]
example : Language.check (rules 2) bufferJob = true := rfl

private def root : Turn (Bool × Bool) := {env := (true, true)}
private def tx := {root with path := [true]}
private def rx := {root with path := [false]}
private def schedule := [root,rx,tx,tx,tx,tx,rx,rx,rx,rx,rx,tx,tx,rx,rx,root,root,root]

/-- The bank starts at ordinary heap slot 1, between two scalar banks. The
    receiver publishes its result to an ordinary System slot; the parent
    consumes it in ordinary System arithmetic after joining the children. -/
def compute := do
  let (_, heap) ← System.exec (.allocate 1 (.lit 2)) (System.initial 3) true
  let (_, heap) ← System.exec (.store 1 (.lit 0) (.lit 10)) heap true
  let (_, heap) ← System.exec (.store 1 (.lit 1) (.lit 31337)) heap true
  let (heap, mobile) ← takeBank heap 1
  let (m, (_, g)) ← Language.run runtime (erase bufferJob) (.active 0 0 (heap,0)) ((), mobile) schedule
  let (ok, (heap, _)) ← m.result?
  return (ok, ← System.getWord? heap 0, ← System.getWord? heap 1, System.banks heap, g.row.terminalIds)

example : compute = some (true,51,42,[0,2],[(1,0)]) := rfl

end Examples

end Colang.Mobile.Entry
