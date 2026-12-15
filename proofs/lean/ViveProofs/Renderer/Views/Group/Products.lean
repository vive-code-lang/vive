-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.States
import ViveProofs.Renderer.Product.Source
import ViveProofs.Renderer.Product.Header

/-! A paired C multiplication captures a product before writing
    either destination. The two C stores can occur in the opposite
    order from the two source instructions. The immutable snapshot
    supplies both fields even when the second store edits an input. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open Interleaving (Addresses Confined)
open Renderer.Product (upper amount)
open C.Views.Program (first last)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions} {scope : Addresses} {m initial : Memory} {pc : Nat}
variable {t : C.Views.Product} {get : C.Scalar.Lookup} {useWide : Bool}

theorem captures (l : Workers.WordVal get t.left a) (r : Workers.WordVal get t.right b) :
    t.fields get = some (upper a b,a*b) := by
  have held : Eval (C.Views.Product.snapshot (Product.big (amount a b))) C.Views.Product.captured .uwide (amount a b) := rfl
  have high := integer (Product.high held)
  have low := integer (Product.low held)
  have full := Product.full l r
  simp only [C.Views.Product.fields,C.Views.Product.top,C.Views.Product.bottom,full,Option.bind_eq_bind,Option.some_bind,high,low]
  rfl

theorem capturedHelper (header : C.Scalar.Header.Product.Accepted useWide text)
    (l : Workers.WordVal get t.left a) (r : Workers.WordVal get t.right b) :
    t.fields get = ((C.Scalar.Header.Product.read useWide text).bind (·.apply a b)).map
      (fun (hi,lo) => (C.Views.toWord hi,C.Views.toWord lo)) := by
  rw [captures l r,Product.verified header]
  have val (v : UInt64) : C.Views.toWord (Product.small v) = v := by simp [C.Views.toWord,Workers.word_cast]
  simp only [Product.expected,Option.map,val]

private abbrev write (s : C.Views.Slots) (i : Nat) (v : UInt64) := s.set! i (some (.word v))

theorem pinned_pair {w : C.Views.Worker} (pins : Loans.Pinned w loc c) (fetch : w.fetch loc = some code)
    (edge : dst ∈ code.targets) (valid : ∀ k, ¬C.Views.Loans.touched w.vars code k → i ≠ k ∧ j ≠ k) :
    Loans.Pinned w dst (write (write c i h) j l) := by
  constructor
  intro k home v src
  have ki : k < c.size := by simpa [write] using (Array.getElem?_eq_some_iff.mp src).1
  have jk : j ≠ k := by rintro rfl; simp [write,ki] at src
  have ik : i ≠ k := by rintro rfl; simp [write,ki,jk] at src
  have seen : c[k]? = some (some (.loan (some home) v)) := by simpa [write,ik,jk] using src
  apply Loans.carry fetch edge (pins.bound seen)
  intro safe
  obtain ⟨left,right⟩ := valid home safe
  simp [write,left,right]

private theorem pinned {w : C.Views.Worker} (pins : Loans.Pinned w loc c) (fetch : w.fetch loc = some (.product t))
    (x : C.Views.word? w.vars t.high = some i) (y : C.Views.word? w.vars t.low = some j) :
    Loans.Pinned w t.finish (write (write c i h) j l) := by
  apply pinned_pair pins fetch (.head _)
  intro k safe
  simpa [C.Views.Loans.touched,(wide x).1,(wide y).1] using safe

theorem multiplication (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s c loc) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) (site : f.proc.code[pc]? = some (.step (.bin op dst x y) k n))
    (match_ : WordProducts.followedBy? f.proc op dst x y k = some pair)
    (fetch : f.worker.fetch loc = some (.product t)) (spec : Produces f.worker x y pair t) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧
      Related im notes policy scope initial next (first t f.worker ⟨loc,c,m.regions⟩ ls) := by
  obtain ⟨_,raw,act₁⟩ := activeStep (m:=m) (op := .bin _ _ _ _) rfl typed (dispatch im typed) cur.typed site
  obtain ⟨a,left,tail⟩ := Result.bind_ok raw
  obtain ⟨b,right,_⟩ := Result.bind_ok tail
  obtain ⟨_,_,_,_,_,at_,one,two,_⟩ := Product.operations (m := m) (policy := policy) match_ left right
  cases Except.ok.inj (one.symm.trans raw)
  obtain ⟨_,ran,act⟩ := activeStep (m:=m) (op := .bin _ _ _ _) rfl typed (dispatch im typed) act₁ at_
  cases Except.ok.inj (two.symm.trans ran)
  obtain ⟨l,r,hi,lo,live⟩ := spec
  have fields := captures (t := t) (cur.storage.arg left l) (cur.storage.arg right r)
  let top := upper a b
  let bottom := a*b
  let half := write c pair.high top
  let out := write half pair.low bottom
  have store : FrameStore f.worker m (Product.write s pair.high top) half :=
    cur.storage.updated (number_bound (wide hi).1) .word
  have first_ := cur.storage.target hi top
  have last_ := store.target lo bottom
  have snapshot : t.prepare f.worker.vars c = some (half,bottom) := by
    simp [C.Views.Product.prepare,fields,top,bottom,half,write,first_]
  have stable : Motion.Stable f.worker.vars (.product t) c out :=
    (Motion.changed (by simp [C.Views.Loans.touched,(wide hi).1])).trans
      (Motion.changed (by simp [C.Views.Loans.touched,(wide lo).1]))
  have finish : Current im notes policy scope m f start pair.finish (Product.results s pair a b) out t.finish :=
    ⟨cur.member,carryExtent cur.gates fetch (.head _) rfl,cur.received,live,act,.op (.op cur.history site one) at_ two,pinned cur.pins fetch hi lo,
      C.Views.Normalized.put (C.Views.Normalized.put cur.normalized first_) last_,store.updated (number_bound (wide lo).1) .word,
      fun r i h => cur.permits r i ((Effects.assign (m:=m) pair.high top).permits r i ((Effects.assign (m:=m) pair.low bottom).permits r i h)),
      Renderer.Views.Ordinal.Tracking.pair fetch (.head _),cur.keep fetch (.head _) rfl stable⟩
  refine ⟨_,Library.advance_step site one,?_⟩
  simp only [first,snapshot]
  refine .writing ?_ (next := .next ⟨f.proc,pair.finish,Product.results s pair a b⟩ ks m) ?_
  · simp only [↓reduceIte]
    rw [ViveProofs.Optimization.BitDemand.intact (f := ⟨_,k,_⟩) at_ (by intro _ bad; contradiction)]
    exact Library.advance_step at_ two
  · simp only [last,last_]
    exact .next finish stack edits

end ViveProofs.Renderer.Views.Group
