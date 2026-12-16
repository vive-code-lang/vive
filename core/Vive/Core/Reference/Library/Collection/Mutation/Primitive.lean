-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Mutation.Edit

/-! A raw instruction reads its holder, index and optional incoming
    item. Its slot writes encode exactly the custody transfer of
    the mathematical edit. -/
namespace Vive.Core.Reference.Library.Collection

namespace Mutation
structure Target where
  edit : Edit
  holder : Nat
  position : Arg := .lit 0
  scalar : Arg := .lit 0
  item : Nat := 0
def Target.op (t : Target) := match t.edit with
  | .write => Op.store t.holder t.position t.scalar
  | .occupy => .sput t.holder t.position t.item
  | .vacate => .stake t.holder t.position t.item
  | .shift => .smove t.holder t.position t.holder t.scalar
  | .push => .put t.holder t.item
  | .pop => .take t.holder t.item
  | .replace => .exchange t.holder t.position t.item
  | .swap => .swap t.holder t.position t.scalar
  | .openCursor => .compactOpen t.item t.holder t.position
  | .closeCursor => .compactClose t.item t.holder
  | .next => .compactNext t.holder t.item
  | .nextBack => .compactNextBack t.holder t.item
  | .refill => .compactKeep t.holder t.item
  | .lastKept => .compactLast t.item t.holder
  | .sliceItem => .borrowCell t.item t.holder t.position
def target? : (op : Op) → Option {t : Target // t.op=op}
  | .store h i val => some ⟨{edit:=.write,holder:=h,position:=i,scalar:=val},rfl⟩
  | .sput h i v => some ⟨{edit:=.occupy,holder:=h,position:=i,item:=v},rfl⟩
  | .stake h i v => some ⟨{edit:=.vacate,holder:=h,position:=i,item:=v},rfl⟩
  | .smove h i k j => if same : h=k then
      some ⟨{edit:=.shift,holder:=h,position:=i,scalar:=j},by subst k;rfl⟩ else none
  | .put h v => some ⟨{edit:=.push,holder:=h,item:=v},rfl⟩
  | .take h v => some ⟨{edit:=.pop,holder:=h,item:=v},rfl⟩
  | .exchange h i v => some ⟨{edit:=.replace,holder:=h,position:=i,item:=v},rfl⟩
  | .swap h i val => some ⟨{edit:=.swap,holder:=h,position:=i,scalar:=val},rfl⟩
  | .compactOpen d s i => some ⟨{edit:=.openCursor,holder:=s,item:=d,position:=i},rfl⟩
  | .compactClose d s => some ⟨{edit:=.closeCursor,holder:=s,item:=d},rfl⟩
  | .compactNext s d => some ⟨{edit:=.next,holder:=s,item:=d},rfl⟩
  | .compactNextBack s d => some ⟨{edit:=.nextBack,holder:=s,item:=d},rfl⟩
  | .compactKeep s d => some ⟨{edit:=.refill,holder:=s,item:=d},rfl⟩
  | .compactLast d s => some ⟨{edit:=.lastKept,holder:=s,item:=d},rfl⟩
  | .borrowCell d s i => some ⟨{edit:=.sliceItem,holder:=s,item:=d,position:=i},rfl⟩
  | _ => none
inductive Wire where | word (a : Arg) | item (n : Nat)
def Wire.value (w : Wire) (s : Slots) := match w with
  | .word a => (readArg s a).map Value.word | .item i => liveAt s i
def Target.wire (t : Target) := match t.edit with
  | .write | .swap | .shift => Wire.word t.scalar
  | .occupy | .push | .replace | .refill => .item t.item
  | _ => .word (.lit 0)

def Target.output (t : Target) (s : Array α) (vacant revised removed : α) := match t.edit with
  | .write | .swap | .shift => s.set! t.holder revised
  | .occupy | .push => (s.set! t.item vacant).set! t.holder revised
  | .openCursor | .closeCursor => (s.set! t.holder vacant).set! t.item removed
  | .refill => (s.set! t.holder revised).set! t.item vacant
  | .lastKept | .sliceItem => s.set! t.item removed
  | .vacate | .pop | .replace | .next | .nextBack => (s.set! t.holder revised).set! t.item removed
def Target.effect (t : Target) (u : Update) (slots : Slots) (m : Memory) : Reference.Effect :=
  ⟨u.ok,if u.ok then t.output slots none (some u.table) (some (if t.edit.shared then u.item.reference else u.item)) else slots,m⟩
private theorem owner (h : form v=some .owner) : ∃ i xs, v=Value.owner i xs := by cases v <;> simp [form] at h ⊢
private theorem view_ (h : form v=some .slice) : ∃ xs lo hi, v=Value.slice xs lo hi := by cases v <;> simp [form] at h ⊢
private theorem compact (h : form v=some .compact) : ∃ i c, v=Value.compact i c := by cases v <;> simp [form] at h ⊢
private theorem sparse (h : form v=some .sparse) : ∃ i xs, v=Value.indexed i xs := by cases v <;> simp [form] at h ⊢
private theorem dense (h : form v=some .buffer) : ∃ i xs, v=Value.buffer i xs := by cases v <;> simp [form] at h ⊢
private theorem word (h : (Wire.word src).value slots=.ok item) : ∃ v, readArg slots src=.ok v ∧ item=.word v := by
  unfold Wire.value at h; cases eq : readArg slots src <;> simp [eq,Except.map] at h
  exact ⟨_,rfl,h.symm⟩
theorem Target.exact {item : Value} (t : Target) (old : liveAt slots t.holder=.ok val) (shape : form val=some t.edit.space)
    (position : readArg slots t.position=.ok i) (data : t.wire.value slots=.ok item) :
    runOp policy slots m t.op=.ok (t.effect (t.edit.perform val i.toNat item) slots m) := by
  rcases t with ⟨e,h,p,s,d⟩
  cases e
  all_goals
    first | obtain ⟨id,xs,rfl⟩ := owner shape | obtain ⟨id,xs,rfl⟩ := sparse shape | obtain ⟨id,xs,rfl⟩ := dense shape | obtain ⟨id,xs,rfl⟩ := compact shape | obtain ⟨xs,lo,hi,rfl⟩ := view_ shape
  all_goals
    first | obtain ⟨v,get,rfl⟩ := word data | have get : liveAt slots d=.ok item := data
  all_goals
    simp only [op,runOp,readIndexed,readBuffer,readCompact,readSharedCompact,Value.referent,
      Core.Compaction.close,old,position,get,Edit.perform,Edit.shared,effect,output,bind,Except.bind,pure,Except.pure]
    split <;> first | rfl | (simp_all [return_,keep] <;> split <;> simp_all)
end Mutation

end Vive.Core.Reference.Library.Collection
