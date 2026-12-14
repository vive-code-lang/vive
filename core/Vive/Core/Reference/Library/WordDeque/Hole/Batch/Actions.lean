-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Hole.Batch.Slots

/-! Match each interval transfer to a straight part of the path.
    The intervening single transfer, when present, crosses the seam. -/
namespace Vive.Core.Reference.Library.WordDeque.Hole.Batch
variable {α : Type} [Resident α]
open Adapter

private def first (k : Route) (l : Leg) := if k.forward then Mark.pos l.src true else .pos l.dst false
private def stop (k : Route) (l : Leg) := if k.forward then Mark.pos l.dst true else .pos l.src false
private def dest (k : Route) (l : Leg) := if k.forward then Mark.pos l.src false else .pos l.dst true

private theorem endpoints (x : Input α k) (p : Path (trip x) l) :
    let t := trip x
    let a := progress t l.src
    let n := loc t l.width
    loc t (first k l) = t.source a n ∧ loc t (stop k l) = t.source a n+n ∧
      loc t (dest k l) = t.dest a n := by
  have line := p.line
  dsimp only
  unfold first stop dest Trip.source Trip.dest
  unfold Trip.line at line
  rw [p.distance,direction x] at line ⊢
  cases f : k.forward <;> simp [f,loc] at line ⊢ <;> omega

private theorem address (x : Input α k) (f : Frame) (mark : f.number? a = some (.ref r))
    (eq : loc (trip x) r = n) (fits : n ≤ (trip x).v.cap) : Image.Address ((env x).slots f) a n := by
  have word : (trip x).v.cap < 2^64 := (trip x).r.valid.word
  subst n; exact .ofWord ((env x).arg mark) (by omega)

private def slide? (k : Route) (l : Leg) (p : ∀ x : Input α k, Path (trip x) l)
    (i : Nat) (a b c : Arg) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (α:=α) (k:=k)) (.smoveWithin i a b c) f m) :=
  if h : f.object? i = some l.src ∧ f.number? a = some (.ref (first k l)) ∧
      f.number? b = some (.ref (stop k l)) ∧ f.number? c = some (.ref (dest k l)) then
    some ⟨true,f.set! i (.object l.dst),m,fun x => by
      let t := trip x
      let u := progress t l.src
      let n := loc t l.width
      obtain ⟨held,left,right,to_⟩ := h
      obtain ⟨begin_,end_,final_⟩ := endpoints x (p x)
      have len : u+n = progress t l.dst := (p x).distance
      obtain ⟨move,done⟩ := t.slide (a:=u) (n:=n) (by rw [len]; exact (p x).fits) (p x).line
      have src : Image.Holds ((env x).slots f) i (t.image u) := .inl ((env x).held held)
      have s : t.source u n+n ≤ t.v.cap := move.src
      have v : t.dest u n+n ≤ t.v.cap := move.dst
      have start := address x f left begin_ (Nat.le_trans (Nat.le_add_right ..) s)
      have stop_ := address x f right end_ s
      have target := address x f to_ final_ (Nat.le_trans (Nat.le_add_right ..) v)
      dsimp only; rw [src.transfer start target stop_ move,done,len,Env.put]; rfl⟩
  else none

private theorem seam {first dest : Arg} (x : Input α k) (cross : k.cross) (f : Frame)
    (held : f.object? i = some .edge) (a : f.number? first = some (.ref (.pos .across false)))
    (b : f.number? dest = some (.ref (.pos .edge false))) :
    runOp policy ((env x).slots f) m (.smove i first i dest) =
      .ok ⟨true,(env x).slots (f.set! i (.object .across)),m⟩ := by
  let t := trip x
  have fits : t.room < t.count := of_decide_eq_true ((crosses x).trans cross)
  have src : Image.Holds ((env x).slots f) i (t.v.hole (t.point t.room)) := .inl ((env x).held held)
  have lt := t.inside (d:=t.room) (Nat.le_of_lt fits)
  have rt := t.inside (d:=t.room+1) fits
  have adj := t.neighborAt fits
  have v : t.v.Valid := t.r.valid
  have from_ : Image.Address ((env x).slots f) first (t.v.pos (t.point (t.room+1))) :=
    ⟨_,(env x).arg a,v.physical_word rt⟩
  have to_ : Image.Address ((env x).slots f) dest (t.v.pos (t.point t.room)) :=
    ⟨_,(env x).arg b,v.physical_word lt⟩
  have live := v.neighbor_live t.spare (t.extent (Nat.le_of_lt fits)) (t.extent fits) adj
  rw [src.move from_ to_ (v.position rt) (v.position lt) live (v.vacancy_at lt),
    v.moving_hole lt rt adj,Env.put]; rfl

def movement (k : Route) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (α:=α) (k:=k)) op f m) := match op with
  | .smoveWithin i a b c =>
    slide? k (k.leg true) (fun x => path x true) i a b c f m <|>
    slide? k (k.leg false) (fun x => path x false) i a b c f m
  | .smove i a j b =>
    if h : k.cross ∧ i=j ∧ f.object? i = some .edge ∧
        f.number? a = some (.ref (.pos .across false)) ∧ f.number? b = some (.ref (.pos .edge false)) then
      some ⟨true,f.set! i (.object .across),m,fun x => by
        obtain ⟨ok,rfl,h,a',b'⟩ := h; exact seam x ok f h a' b'⟩ else none
  | _ => none

end Vive.Core.Reference.Library.WordDeque.Hole.Batch
