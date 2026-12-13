-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.LoanSplit
import Vive.Core.Optimize.ReturnBounds.Frame
import Vive.Core.Optimize.Elision.Provider
import Vive.Core.Native.Transfers.Separation.Views
import Vive.Core.CallFrameProof
import Vive.Core.Reference.Interleaving.ByteSteps
import Vive.Core.Reference.Interleaving.Layouts

namespace Vive.Core.LoanSplit
open Reference Native.Transfers.Separation Analysis.Reachable

private abbrev Relation := Nat → Option Value → Option Value → Option Value → Prop

private def Holds (s : LoanSplit) (r : Relation) (u v : Slots) : Phase → Prop
  | .input => v[s.parent]? = u[s.parent]?
  | .issued => r u.size u[s.parent]! v[s.left]! v[s.right]!
  | .lost => True

private def Valid (s : LoanSplit) (p : Checked) (issues : Op → Bool) (r : Relation) :=
  ∀ {policy grant op u v}, issues op → CallFrame.Success p policy grant op u v → Holds s r u v .issued

private theorem succeeds {issues : Op → Bool} (s : LoanSplit) (valid : Valid s p issues r) (test : s.checked issues q)
    (history : Provider.History p policy supply q start pc returned)
    (exit : q.code[pc]? = some (.ret true)) : Holds s r start returned .issued := by
  let reached := fun (q : CheckedProc) (initial : Slots) pc (values : Slots) =>
    ∃ a, Reach [(0,Phase.input)] (s.next issues q.code) (pc,a) ∧ Holds s r initial values a
  have at_ : reached q start pc returned := by
    refine CallFrame.follow reached (fun _ _ => ⟨.input,.root List.mem_cons_self,rfl⟩)
      (fun site ih => ?_) (fun ok site width ih possible kept done => ?_) history
    · obtain ⟨a,prior,known⟩ := ih
      exact ⟨a,.step prior (by simp [next,site];rfl) (by simp),known⟩
    obtain ⟨a,prior,known⟩ := ih
    refine ⟨_,.step prior ?_ (CallFrame.outcome (facts := a) (next := s.step issues a) site possible),?_⟩
    · simp [next,site]
    cases a with
    | lost => trivial
    | input =>
      simp only [step]
      split
      · rename_i accepted
        obtain ⟨yes,make⟩ := Bool.and_eq_true_iff.mp accepted
        simp only [Holds] at known
        simpa [Holds,CallInventory.value_eq_join,width,known] using valid make (done yes)
      · split
        · exact (kept _ ‹_›).trans known
        · trivial
    | issued =>
      simp only [step]
      split
      · rename_i keep
        obtain ⟨l,r'⟩ := Bool.and_eq_true_iff.mp keep
        simpa [Holds,CallInventory.value_eq_join,kept _ l,kept _ r'] using known
      · trivial
  obtain ⟨a,visited,law⟩ := at_
  have accepted := (Bool.and_eq_true_iff.mp test).2
  cases result : extendFromRoots [(0,Phase.input)] (s.next issues q.code) {} with
  | error _ => rw [result] at accepted; cases accepted
  | ok rows =>
    obtain ⟨_,seen⟩ := (extendFromRoots_iff (by simp [Closed])).mp ⟨rows,result⟩
    obtain ⟨_,hit,closed⟩ := reachableFromRoots_exact seen
    obtain ⟨_,ok,_⟩ := closed _ ((hit _).mpr visited)
    simp only [next,exit] at ok
    split at ok
    · subst a; exact law
    · contradiction

private def copies (i j : Nat) : Op → Bool
  | .object (.reborrow dst src) => dst == j && src == i
  | _ => false

/-- Follow an intact descriptor to a particular output on every success. -/
def forwards (i j : Nat) (q : CheckedProc) :=
  (LoanSplit.mk i j j).checked (copies i j) q

theorem forwarded (accepted : forwards i j q) (inside : j < initial.size)
    (run : Provider.History p policy grant q initial pc values) (exit : q.code[pc]? = some (.ret true)) :
    values[j]! = initial[i]! := by
  have valid : Valid ⟨i,j,j⟩ p (copies i j)
      (fun n x y _ => j < n → y = x) := by
    intro _ _ op u v made executed room
    unfold copies at made
    split at made <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq] at made
    obtain ⟨rfl,rfl⟩ := made
    cases executed with
    | scheduled obs => cases obs
    | primitive raw _ =>
      obtain ⟨item,read,done⟩ := Result.bind_ok raw
      cases done
      exact (liveAt_iff.mp (liveAt_set_self room item)).trans (liveAt_iff.mp read).symm
  exact succeeds _ valid accepted run exit inside

def Descends (parent child : Option Value) (width := 1) : Prop :=
  ∀ c, child = some (.byteView c) → ∃ p, parent = some (.byteView p) ∧
    ByteOrigin.Within (ByteOrigin.extent p width) (ByteOrigin.extent c width)

private theorem Descends.widen (h : Descends x y) (pos : 0 < width) : Descends x y width := by
  intro child seen
  obtain ⟨parent,given,sub⟩ := h child seen
  refine ⟨parent,given,?_⟩
  rw [ByteOrigin.extent_scale,ByteOrigin.extent_scale]
  exact Interleaving.Objects.scaled sub width width pos (Nat.le_refl _)

theorem Descends.trans (a : Descends x y n) (b : Descends y z n) : Descends x z n := by
  intro c hc
  obtain ⟨p,hp,child⟩ := b c hc
  obtain ⟨v,hv,parent⟩ := a p hp
  exact ⟨v,hv,parent.then child⟩

private theorem installed {src dst : Nat} {before : Slots} {out : Effect} (read : before[src]! = some (.byteView v))
    (write : out.slots = before.set! dst (some (.byteView child))) (inside : ByteOrigin.Within v child) :
    Descends before[src]! out.slots[dst]! := by
  intro w seen
  rw [write] at seen
  have bound := Ownership.inFrame seen
  simp [Array.set!_eq_setIfInBounds] at bound
  simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,bound] at seen
  subst w
  exact ⟨v,read,inside⟩

private theorem opened (raw : runOp policy before m (.openWindow win) = .ok out) (ok : out.ok) :
    Descends before[win.source]! out.slots[win.dst]! := by
  rcases Interleaving.Hosted.window_effect raw with ⟨bad,_⟩ | ⟨v,child,_,read,write,inside⟩
  · rw [bad] at ok; contradiction
  exact installed read write inside

/-- A typed prefix changes only the length. It descends both as a
    descriptor and when its length is converted to bytes. -/
private theorem prefix_ (raw : runOp policy before m (.object (.view dst src (.lit 0) n ⟨layout,.same⟩)) = .ok out)
    (ok : out.ok) : Descends before[src]! out.slots[dst]! := by
  obtain ⟨v,read,step⟩ := Result.bind_ok raw
  obtain ⟨_,zero,step⟩ := Result.bind_ok step
  cases zero
  obtain ⟨count,_,step⟩ := Result.bind_ok step
  simp [ObjectShape.Opening.byElement,show (ObjectShape.OpenMode.same != .fromBytes) = true from rfl,
    show (ObjectShape.OpenMode.same == .toBytes) = false from rfl] at step
  split at step
  · cases step; contradiction
  · cases step
    exact installed (readByteView_iff.mp read) rfl ⟨rfl,Nat.le_refl _,by simp; omega⟩

private theorem lens (input output : Nat) :
    Valid ⟨input,output,output⟩ p (opens input output) (fun _ x y _ => Descends x y) := by
  intro _ _ op u v made executed
  cases executed with
  | native _ _ | call _ _ _ _ => contradiction
  | scheduled obs => cases obs <;> contradiction
  | primitive raw ok =>
    unfold opens at made
    split at made <;> try contradiction
    all_goals simp only [Bool.and_eq_true,beq_iff_eq] at made
    · obtain ⟨rfl,rfl⟩ := made
      exact fun v held => ⟨v,Interleaving.Objects.reborrowed raw held,.refl v⟩
    · obtain ⟨rfl,rfl⟩ := made
      exact opened raw ok
    · obtain ⟨⟨rfl,rfl⟩,rfl⟩ := made
      exact prefix_ raw ok

private theorem published (result : output? xs ws j = some dst)
    (done : prepareCall u xs ws = .ok (some (args,parents)))
    (held : (restoreArgs (moveArgs u xs) xs (restoreParents parents values))[dst]! = some v) :
    values[j]! = some v := by
  unfold output? at result
  split at result
  · contradiction
  · rename_i plain
    have outside : ∀ w ∈ ws, w.position ≠ j := by simpa using plain
    rw [CallInventory.value_eq_join] at held ⊢
    have restored := ReturnBounds.actual_slot result _ _ held
    rwa [restoreParents_other _ _ (prepare_plain done outside).2] at restored

theorem returned (ok : lent q xs ws i dst)
    (done : prepareCall u xs ws = .ok (some (args,parents))) (pos : i < xs.length)
    (run : Provider.History p policy grant q (entrySlots q args) ret values)
    (exit : q.code[ret]? = some (.ret true)) :
    Descends args[i]! (restoreArgs (moveArgs u xs) xs (restoreParents parents values))[dst]! := by
  let j := xs.idxOf dst
  obtain ⟨hit,valid⟩ := Bool.and_eq_true_iff.mp ok
  have bound : i < args.size := by rw [prepare_size done]; exact pos
  have law : Descends (entrySlots q args)[i]! values[j]! := succeeds _ (lens i j) valid run exit
  rw [entrySlots_value bound] at law
  exact fun v held => law v (published (beq_iff_eq.mp hit) done held)

private theorem narrowed {i parent : Nat} (prep : prepareCall s xs ws = .ok (some (actual,parents)))
    (arg : xs[i]? = some parent) (units : ∀ w ∈ ws, w.position = i → w.stride = n) : Descends s[parent]! actual[i]! n := by
  intro child live
  have at_ : actual[i]? = some (some (.byteView child)) := by
    cases found : actual[i]? <;> simp [CallInventory.value_eq_join,found] at live
    simp [live]
  exact prepare_byte_view prep arg at_ (fun w hit at_ => Nat.le_of_eq (units w hit at_))

/-- Each child is inside the original lender, even through further narrows.
    Distinct lenders alone would not prove disjointness. -/
def ChildrenAt (width : Nat) (parent left right : Option Value) :=
  Descends parent left width ∧ Descends parent right width ∧ ∀ x y, left = some (.byteView x) →
    right = some (.byteView y) → (ByteOrigin.extent x width).span.disjoint (ByteOrigin.extent y width).span

abbrev Children := ChildrenAt 1

private theorem separate {parent : Option Value} (pos : 0 < width) (apart : Separate u i j width)
    (a : Descends parent u[i]! width) (b : Descends parent u[j]! width)
    (l : Descends u[i]! x) (r : Descends u[j]! y) : ChildrenAt width parent x y := by
  have l := l.widen pos
  have r := r.widen pos
  refine ⟨a.trans l,b.trans r,?_⟩
  intro x y hx hy
  obtain ⟨v,left,lo⟩ := l x hx
  obtain ⟨w,right,hi⟩ := r y hy
  apply Memory.Span.disjoint_subspans _ lo.spans hi.spans
  apply Memory.Span.disjoint_iff.mpr
  intro m n hm hn eq
  have same := congrArg Prod.fst eq
  have cell := congrArg Prod.snd eq
  simp only [Memory.Span.addr,ByteView.span] at *
  exact apart _ _ left right _ ((ByteOrigin.extent v width).start + m) ⟨rfl, by omega⟩ ⟨same.symm, by omega⟩
private theorem splitCall (pos : 0 < width) (accepted : s.windows q xs a b width)
    (prep : prepareCall src xs [a,b] = .ok (some (args,parents)))
    (run : Provider.History p policy grant q (entrySlots q args) ret values)
    (exit : q.code[ret]? = some (.ret true)) :
    Holds s (fun _ => ChildrenAt width) src (restoreArgs (moveArgs src xs) xs (restoreParents parents values)) .issued := by
  simp only [windows,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at accepted
  obtain ⟨⟨⟨⟨⟨⟨aw,bw⟩,ne⟩,left⟩,right⟩,apart⟩,facts⟩ := accepted
  have units : ∀ w ∈ [a,b], w.stride = width := by simp [aw,bw]
  have l := (List.getElem?_eq_some_iff.mp left).1
  have r := (List.getElem?_eq_some_iff.mp right).1
  have split : Split xs [a,b] a.position b.position :=
    ⟨by simp [l,r],by simp [ne],a,by simp,b,by simp,rfl,rfl,apart⟩
  have separated := split.call (fun w hit _ => units w hit) (by simp [left,right]) prep
  rcases facts with ⟨x,y⟩ | ⟨x,y⟩
  · exact separate pos separated (narrowed prep left (fun w hit _ => units w hit)) (narrowed prep right (fun w hit _ => units w hit))
      (returned x prep l run exit) (returned y prep r run exit)
  · have swapped : Separate args b.position a.position width :=
      fun x y hx hy r i m n => separated y x hy hx r i n m
    exact separate pos swapped (narrowed prep right (fun w hit _ => units w hit)) (narrowed prep left (fun w hit _ => units w hit))
      (returned x prep r run exit) (returned y prep l run exit)

private theorem inspected (pos : 0 < width) (s : LoanSplit) : Valid s p (s.issues p.findProc? width) (fun _ => ChildrenAt width) := by
  intro _ _ op u v made executed
  unfold issues at made
  split at made <;> try contradiction
  cases executed with
  | primitive raw _ => cases raw
  | scheduled obs => cases obs
  | native found leaf => rw [found] at made; simp [windows,lent,checked,leaf] at made
  | call prep found run exit =>
    simp only [found,Option.any_some] at made
    exact splitCall pos made prep run exit

/-- Every successful publication of this pair keeps its two physical
    footprints disjoint. Width counts bytes per represented element. -/
theorem issued {s : LoanSplit} (accepted : s.checked (s.issues p.findProc? width) q)
    (left : output? xs ws s.left = some l) (right : output? xs ws s.right = some r)
    (done : prepareCall u xs ws = .ok (some (args,parents)))
    (run : Provider.History p policy grant q (entrySlots q args) pc values)
    (exit : q.code[pc]? = some (.ret true)) :
    Separate (restoreArgs (moveArgs u xs) xs (restoreParents parents values)) l r width := by
  intro a b x y region pos first last
  have positive : 0 < width := by
    cases width
    · simp [Interleaving.covers,ByteOrigin.extent] at first
      omega
    · omega
  have law := succeeds s (inspected positive s) accepted run exit
  have apart := law.2.2 a b (published left done x) (published right done y)
  simp only [Memory.Span.disjoint,ByteView.span,Interleaving.covers] at apart first last
  rcases apart with h | h | h | h | h
  · exact h (first.1.trans last.1.symm)
  all_goals omega

/-- At every successful return of the checked local split, the two observed
    views are within the incoming parent and disjoint, including empty views. -/
theorem infer_sound (hit : infer p.findProc? q = some s)
    (run : Provider.History p policy grant q input pc values)
    (exit : q.code[pc]? = some (.ret true)) :
    Children input[s.parent]! values[s.left]! values[s.right]! := by
  simp only [infer, Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,_,_,checked,rfl⟩ := hit
  exact succeeds _ (inspected Nat.zero_lt_one _) (by simpa [guard] using checked) run exit

/-- A caller may have narrowed its input. Only the final writebacks of
    undisturbed child positions can receive the split. -/
theorem actual_sound {s t : LoanSplit} (mapped : s.actual? xs ws = some t)
    (done : prepareCall u xs ws = .ok (some (args,parents)))
    (law : Children (entrySlots q args)[s.parent]! values[s.left]! values[s.right]!) :
    let out := restoreArgs (moveArgs u xs) xs (restoreParents parents values)
    Children u[t.parent]! out[t.left]! out[t.right]! := by
  simp only [actual?,guard,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at mapped
  obtain ⟨_,check,a,ha,b,hb,c,hc,rfl⟩ := mapped
  split at check <;> try contradiction
  rename_i bytes
  have bound : s.parent < args.size := by rw [prepare_size done]; exact (List.getElem?_eq_some_iff.mp ha).1
  rw [entrySlots_value bound] at law
  have src := narrowed (n := 1) done ha (fun w hit eq => by simpa [eq] using List.all_eq_true.mp bytes w hit)
  exact ⟨fun _ h => src.trans law.1 _ (published hb done h),
    fun _ h => src.trans law.2.1 _ (published hc done h),
    fun _ _ h j => law.2.2 _ _ (published hb done h) (published hc done j)⟩

theorem call_sound {p : Checked} (hit : (infer (p.proceduresByName[·]?) q).bind (·.actual? xs ws) = some s)
    (done : prepareCall u xs ws = .ok (some (args,parents)))
    (run : Provider.History p policy grant q (entrySlots q args) pc values)
    (exit : q.code[pc]? = some (.ret true)) :
    let out := restoreArgs (moveArgs u xs) xs (restoreParents parents values)
    Children u[s.parent]! out[s.left]! out[s.right]! := by
  obtain ⟨_,made,mapped⟩ := Option.bind_eq_some.mp hit
  rw [funext p.proceduresByName_eq] at made
  exact actual_sound mapped done (infer_sound made run exit)

end Vive.Core.LoanSplit
