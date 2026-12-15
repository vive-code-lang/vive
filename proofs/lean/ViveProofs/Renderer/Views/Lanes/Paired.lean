-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Lanes.Passage
import Vive.C.Views.Lanes.Paired

/-! Replay both reductions with their byte-dependent clocks. The
    scalar loop alternates flag and total writes. The capped loop
    publishes both flags before either total. All six slots are apart. -/
namespace ViveProofs.Renderer.Views.Lanes.Paired
open Vive C.Views
open C.Views.Lanes hiding Phase Action
open C.Views.Lanes.Paired (Role registers Phase Row Bits)
variable {w : Worker} {p : Plan} {c : Counts} {s t : Slots}
variable (k : C.Views.Lanes.Paired.Layout w p c)

theorem included (j : Role) : j ∈ registers := by
  cases j <;> simp [registers]

theorem wordAt (j : Role) : word? w.vars (j.place p c) = some (k.pos j) :=
  (k.bound j (included j)).1

private theorem apart (ne : j ≠ b) : k.pos j ≠ k.pos b :=
  fun same => ne ((k.bound j (included j)).2.2.2 b (included b) same)

def paint (s : Slots) (v : Role → UInt64) : List Role → Slots
  | [] => s
  | j::rest => Paint.slot (paint s v rest) (k.pos j) (v j)

@[simp] theorem size (ids : List Role) : (paint k s v ids).size = s.size := by
  induction ids <;> simp [paint,Paint.slot, *]

theorem placed (extent : w.vars.length ≤ s.size) (j : Role) (ids : List Role) :
    (paint k s v ids)[k.pos j]? = if j ∈ ids then some (some (.word (v j))) else s[k.pos j]? := by
  induction ids with
  | nil => simp [paint]
  | cons b rest ih =>
    by_cases h : b = j
    · subst b
      have room := Nat.lt_of_lt_of_le (word_bound (wordAt k j)) extent
      simp [paint,Paint.slot,room]
    · simp [paint,Paint.slot,apart k h,Ne.symm h,ih]

theorem remote (away : ∀ j, k.pos j ≠ i) (ids : List Role) :
    (paint k s v ids)[i]? = s[i]? := by
  induction ids with
  | nil => rfl
  | cons b rest ih => simp [paint,Paint.slot,away b,ih]

theorem replaces (es : w.vars.length ≤ s.size) (et : w.vars.length ≤ t.size)
    (old : ∀ i, (∀ j, k.pos j ≠ i) → s[i]? = t[i]?)
    (left : ∀ j, j ∈ a) (right : ∀ j, j ∈ b) : paint k s v a = paint k t v b := by
  apply Array.ext_getElem?
  intro i
  by_cases used : ∃ j, k.pos j = i
  · obtain ⟨j,rfl⟩ := used
    simp [placed k es,placed k et,left,right]
  · have out : ∀ j, k.pos j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [remote k out,remote k out,old _ out]

theorem current (extent : w.vars.length ≤ s.size) (j : Role) (ids : List Role) :
    readWord (paint k s v ids) (k.pos j) = if j ∈ ids then some (v j) else readWord s (k.pos j) := by
  by_cases mem : j ∈ ids <;> simp [readWord,placed k extent,mem]

theorem view (ids : List Role) : readView (paint k s v ids) k.src = readView s k.src := by
  unfold readView
  rw [remote k (fun j => (k.bound j (included j)).2.2.1.symm)]

theorem stop (ids : List Role) : limit w.vars (paint k s v ids) p.range.limit = limit w.vars s p.range.limit := by
  cases term : p.range.limit with
  | fixed => rfl
  | arg key =>
    cases pos : word? w.vars key with
    | none => simp [limit,pos]
    | some i =>
      have away (j) : k.pos j ≠ i := by
        have ne := (k.bound j (included j)).2.1
        simp [Limit.away,term,pos] at ne
        exact Ne.symm ne
      simp [limit,pos,readWord,remote k away]

variable {k} {get : Program.Resolver}
abbrev Sums := Bool → UInt64

structure At (k : C.Views.Lanes.Paired.Layout w p c) (s : Slots) (a : Descriptor) (i hi : UInt64) (sum : Sums) : Prop where
  extent : w.vars.length ≤ s.size
  index : readWord s (k.pos .cursor) = some i
  limit_ : limit w.vars s p.range.limit = some hi
  region : readView s k.src = some a
  totals : ∀ b, readWord s (k.pos (.total b)) = some (sum b)

open C.Views.Lanes.Paired (arm side)
variable (h : At k s a i hi z)

def plus (a b : Sums) : Sums := fun j => a j + b j
def units (row : Row) : Sums := fun j => (side row.2 j).toUInt64

def values (row : Row) (sum : Sums) (pos : UInt64) : Role → UInt64
  | .cursor => pos
  | .sample => row.1.toUInt64
  | .flag b => units row b
  | .total b => sum b

def writes : Phase → List Role
  | .enter | .read => []
  | .flag false => [.sample]
  | .sum false => [.flag false,.sample]
  | .flag true => [.total false,.flag false,.sample]
  | .sum true => [.flag true,.total false,.flag false,.sample]
  | .step => [.total true,.flag true,.total false,.flag false,.sample]
  | .done => [.cursor,.total true,.flag true,.total false,.flag false,.sample]

private theorem all_ (j : Role) : j ∈ writes .done := by cases j <;> simp [writes]

def finish (k : C.Views.Lanes.Paired.Layout w p c) (s : Slots) (row : Row) (sum : Sums) (pos : UInt64) :=
  paint k s (values row sum pos) (writes .done)

def frame (k : C.Views.Lanes.Paired.Layout w p c) (s : Slots) (row : Row) (z : Sums) (i : UInt64) (stage : Phase) :=
  paint k s (values row (plus z (units row)) (i+1)) (writes stage)

include h

theorem At.after (row) (sum) (pos) : At k (finish k s row sum pos) a pos hi sum :=
  ⟨by simpa [finish] using h.extent,by simp [finish,current k h.extent,all_,values],
   by simpa [finish,stop] using h.limit_,by simpa [finish,view] using h.region,
   fun _ => by simp [finish,current k h.extent,all_,values]⟩

theorem At.overwrite : finish k (finish k s x u m) y v n = finish k s y v n :=
  replaces k (h.after x u m).extent h.extent (fun _ out => remote k out _) all_ all_

theorem At.store (v : Role → UInt64) (ids) (j : Role) :
    putWord w.vars (paint k s v ids) (j.place p c) (v j) = some (paint k s v (j::ids)) := by
  have room := Nat.lt_of_lt_of_le (word_bound (wordAt k j)) h.extent
  exact Paint.storeSlot (wordAt k j) (by simpa using room)

theorem At.descriptor : getView w.vars s p.range.source = some a := by simp [getView,k.view,h.region]

theorem At.cursor : Workers.WordVal (lookup w.vars s) (word p.range.cursor) i :=
  cell (wordAt k .cursor) h.index

variable (row : Row)

private theorem seen (b : Bool) : readWord (frame k s row z i (.flag b)) (k.pos .sample) = some row.1.toUInt64 := by
  cases b <;> simp [frame,current k h.extent,writes,values]

private theorem corresponds (reads : C.Views.Lanes.Paired.lone p e) :
    e.eval (lookup w.vars (frame k s row z i (.flag b))) = e.eval (sensor p.last row.1) := by
  apply Scoped.reads_value
  intro o mem
  rw [reads _ mem]
  simpa [sensor, Role.place] using lookup_word (wordAt k .sample) (seen h row b)

private theorem summed (b : Bool) :
    value (lookup w.vars (frame k s row z i (.sum b))) (C.Views.Lanes.Paired.update (arm c b)) =
      some (plus z (units row) b) := by
  have x : readWord (frame k s row z i (.sum b)) (k.pos (.total b)) = some (z b) := by
    cases b <;> simp [frame,current k h.extent,writes,h.totals]
  have y : readWord (frame k s row z i (.sum b)) (k.pos (.flag b)) = some (units row b) := by
    cases b <;> simp [frame,current k h.extent,writes,values]
  exact integer (added (cell (wordAt k (.total b)) x) (cell (wordAt k (.flag b)) y) (.inl rfl))

private theorem writeFrame (j) (next_ : writes t' = j :: writes ph) :
    putWord w.vars (frame k s row z i ph) (Role.place p c j)
      (values row (plus z (units row)) (i+1) j) = some (frame k s row z i t') := by
  unfold frame; rw [next_]; exact h.store _ _ _

variable {row}
open C.Views.Lanes.Paired (Action)
private theorem step (span : i < hi) (fit : i < a.len) (read : a.load? heap i = some row.1)
    (op : Action p c row.1 row.2 ph block t' lbl) :
    block.eval w.vars (frame k s row z i ph) heap =
      some (.running ⟨lbl,frame k s row z i t',heap⟩) := by
  cases op with
  | jump => rfl
  | below => simp [Block.eval,frame,writes,paint,less,test_lt h.cursor (from_limit h.limit_),span]
  | sample ok =>
    exact load_byte ok h.descriptor h.cursor fit read
      (writeFrame h row .sample (ph:=.read) (t':=.flag false) rfl)
  | @branch e yes b y n refs got =>
    have eq := corresponds h row (b:=b) refs
    unfold C.Views.test at got
    simp [Block.eval,C.Views.test,eq,got]
  | @flag e b l refs got =>
    have hit : value (lookup w.vars (frame k s row z i (.flag b))) e = some (units row b) := by
      unfold value; rw [corresponds h row refs]; exact got
    have pass := writeFrame h row (.flag b) (ph:=.flag b) (t':=.sum b) (by cases b <;> rfl)
    simp only [Role.place,values] at pass
    simp [Block.eval,hit,pass]
  | @sum b l =>
    have pass := writeFrame h row (.total b) (ph:=.sum b) (t':=C.Views.Lanes.Paired.next b) (by cases b <;> rfl)
    simp only [Role.place,values] at pass
    simp [Block.eval,summed h row,pass]
  | advance unit =>
    have ix : readWord (frame k s row z i .step) (k.pos .cursor) = some i := by
      simp [frame,current k h.extent,writes,h.index]
    have hit := unitSum unit (cell (wordAt k .cursor) ix)
    have pass := writeFrame h row .cursor (ph:=.step) (t':=.done) rfl
    simp only [Role.place,values] at pass
    simp [Block.eval,hit,pass]

theorem path (span : i < hi) (fit : i < a.len) (read : a.load? heap i = some row.1)
    (chain : Route w (Action p c row.1 row.2) dest loc status n) :
    Program.Passage get Packed.portable n (.go w ⟨loc,frame k s row z i status,heap⟩ ks)
      (.go w ⟨dest.1,frame k s row z i dest.2,heap⟩ ks) := by
  induction chain with
  | done => exact .done
  | more hit op _ ih =>
    have one := ScalarTrace.one hit (by cases op <;> rfl) (step h span fit read op)
    exact one.pass.then_ ih
omit h

open C.Views.Lanes.Paired (cycle good sample column)
abbrev price := C.Views.Lanes.Paired.cost
abbrev Replay := C.Views.Lanes.Paired.Shape
abbrev Chain (w : Worker) (p : Plan) (c : Counts) (row : Row) :=
  Route w (Action p c row.1 row.2) (p.fallback,.done) p.fallback .enter (price w p c row)

theorem select (r : Replay w p c) (x : UInt8) :
    ∃ y, sample c x = some (x,y) ∧ (∀ j, (side y j).toNat ≤ 1) ∧ Chain w p c (x,y) := by
  have ok := List.all_eq_true.mp r.verified x (item x)
  cases eq : c.bits x with
  | none => simp [good,eq] at ok
  | some y =>
    cases hit : C.Views.Lanes.Paired.cycle w p c x y with
    | none => simp [good,eq,hit] at ok
    | some n =>
      simp [good,eq,hit] at ok
      refine ⟨y,by simp [sample,eq],?_,?_⟩
      · intro j; cases j
        · exact ok.1
        · exact ok.2
      · simpa [Chain,price,C.Views.Lanes.Paired.cost,hit] using n.property

theorem opens (r : Replay w p c) :
    Program.advance get w ⟨p.fallback,s,heap⟩ ks = Program.ordinary get w ⟨p.fallback,s,heap⟩ ks := by
  obtain ⟨y,_,_,chain⟩ := select r 0
  unfold Chain at chain
  generalize price w p c _ = n at chain
  cases chain with
  | more hit op _ => rw [Program.advance,hit]; cases op <;> rfl

open C.Views.Lanes.Paired (add)
theorem At.publish (h : At k s a i hi z) (last : Row) (dv : Sums) (to_ : UInt64) :
    C.Views.Lanes.Paired.commit w.vars p c s to_ last (dv false) (dv true) =
    some (finish k s last (plus z dv) to_) := by
  let set := values last (plus z dv) to_
  let flags : List Role := [.flag true,.flag false,.sample]
  have inc (j) (ids) (n : .total j ∉ ids) :
      add w.vars (paint k s set ids) (arm c j).total (dv j) =
      some (paint k s set (.total j::ids)) := by
    have old : readWord (paint k s set ids) (k.pos (.total j)) = some (z j) := by
      simp [current k h.extent,n,h.totals]
    have num := integer (cell (wordAt k (.total j)) old)
    simp only [Role.place] at num
    simp only [add, num, bind, Option.bind]
    exact h.store set ids (.total j)
  have f0 := h.store set [] .sample
  have f1 := h.store set [.sample] (.flag false)
  have f2 := h.store set [.flag false,.sample] (.flag true)
  have a := inc false flags (by simp [flags])
  have b := inc true (.total false::flags) (by simp [flags])
  have j := h.store set (.total true::.total false::flags) .cursor
  simp only [Role.place,arm,side,Bool.false_eq_true,if_false,if_true] at f0 f1 f2 a b j
  change putWord w.vars s p.last last.1.toUInt64 = _ at f0
  change putWord w.vars _ c.a.value last.2.1.toUInt64 = _ at f1
  change putWord w.vars _ c.b.value last.2.2.toUInt64 = some (paint k s set flags) at f2
  change putWord w.vars _ p.range.cursor to_ = _ at j
  simp only [C.Views.Lanes.Paired.commit,bind,Option.bind,f0,f1,f2,a,b,j, Option.some.injEq]
  apply replaces k h.extent h.extent (fun _ _ => rfl) _ all_
  intro r; cases r <;> simp [flags]

def counts (rows : List Row) : Sums := fun j => fold .add32 (column j rows)
def ticks (w : Worker) (p : Plan) (c : Counts) (rows : List Row) := (rows.map (price w p c)).sum

private theorem single (row : Row) : counts [row] = units row := by
  funext j; simp [counts,units,column,fold]

private theorem join_ (row : Row) (rows : List Row) :
    plus (plus z (units row)) (counts rows) = plus z (counts (row :: rows)) := by
  funext j; simp [counts,units,column,fold,Method.combine,plus,UInt64.add_assoc]

abbrev Valid (row : Row) := ∀ j, (side row.2 j).toNat ≤ 1

theorem group {r : Replay w p c} (h : At r.toLayout s a i hi z)
    (pos : 0 < n) (fit : Space i hi a.len n) (hit : samples a heap i n = some xs) :
    ∃ rows last, xs.mapM (sample c) = some rows ∧ rows.length = n ∧
      (∀ row ∈ rows, Valid row) ∧ rows.getLast? = some last ∧
      Tour get w ks heap p (ticks w p c rows) s (finish r.toLayout s last (plus z (counts rows)) (cursor i n)) := by
  induction n generalizing xs i s z with
  | zero => omega
  | succ n ih =>
    rw [samples] at hit
    obtain ⟨b,got,more⟩ := Option.bind_eq_some.mp hit
    obtain ⟨ys,read,eq⟩ := Option.bind_eq_some.mp more
    cases Option.some.inj eq
    obtain ⟨y,val,ok,chain⟩ := select r b
    have pass : Tour get w ks heap p (price w p c (b,y)) s (finish r.toLayout s (b,y) (plus z (units (b,y))) (i+1)) :=
      path h (row:=(b,y)) (bound fit pos).1 (bound fit pos).2 got chain
    by_cases empty : n = 0
    · subst n
      cases Option.some.inj read
      exact ⟨[(b,y)],(b,y),by simp [val],rfl, by simpa [Valid] using ok, rfl,by simpa [ticks,cursor,single] using pass⟩
    · have tail_ : Space (i+1) hi a.len n := tail fit (k:=1) (by omega)
      obtain ⟨rows,last,all_,size,good,done_,rest⟩ := ih (h.after (b,y) (plus z (units (b,y))) (i+1)) (by omega) tail_ read
      have both := pass.then_ rest
      have e : cursor (i+1) n = cursor i (n+1) := by rw [Nat.add_comm n 1,cursor_add]; rfl
      rw [h.overwrite,join_,e] at both
      refine ⟨(b,y)::rows,last,by simp [List.mapM_cons,val,all_],by simp [size],?_,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨ok,good⟩
      · rw [List.getLast?_cons,done_]; rfl
      · simpa [ticks,Nat.add_comm] using both

private theorem subtotal32 {rows : List Row} (len : rows.length < 2^32) (ok : ∀ row ∈ rows, Valid row) (b : Bool) :
    Method.add32.subtotal (column b rows) = some (counts rows b) := by
  have bound : Allowance .add32 0 ((column b rows).length * 1) := by simpa [Allowance,column] using len
  have small (x) (mem : x ∈ column b rows) : x.toNat ≤ 1 := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    exact ok r hr b
  simpa [Method.subtotal,counts] using limited bound small

variable {r : Replay w p c}
theorem iterate (valid : Readable a heap) (h : At r.toLayout s a i hi z) (allowed : Guarded i hi a.len n) :
    ∃ t m, C.Views.Lanes.Paired.iterate w p c a heap s i n = some (m,t) ∧ Tour get w ks heap p m s t := by
  induction n using Nat.strongRecOn generalizing i s z with
  | ind n ih =>
    by_cases e : n = 0
    · subst n
      exact ⟨s,0,by rw [C.Views.Lanes.Paired.iterate];rfl,.done⟩
    have len := r.limit
    have fit := allowed (by omega)
    have pos : 0 < min n c.cap := by omega
    have le : min n c.cap ≤ n := by omega
    obtain ⟨xs,read,_⟩ := samples_exist valid (smaller fit le)
    obtain ⟨rows,last,all_,size,good,end_,pass⟩ := group (get:=get) (ks:=ks) h pos (smaller fit le) read
    have sub := subtotal32 (rows:=rows) (by omega) good
    let next := cursor i (min n c.cap)
    obtain ⟨t,m,run_,trail⟩ := ih (n-min n c.cap) (by omega) (h.after last (plus z (counts rows)) next) (fun _ => tail fit le)
    refine ⟨t,ticks w p c rows+m,?_,?_⟩
    · rw [C.Views.Lanes.Paired.iterate]
      unfold next cursor at run_
      simp [e,pos,read,all_,sub,end_,h.publish,run_,ticks,price]
    · rw [Nat.add_comm]
      exact pass.then_ trail

theorem run (valid : Readable a heap) (h : At r.toLayout s a i hi z) :
    ∃ t m, C.Views.Lanes.Paired.run w p c s heap = some (m,t) ∧ Tour get w ks heap p m s t := by
  unfold C.Views.Lanes.Paired.run
  simp only [bind,Option.bind,integer h.cursor,integer (from_limit h.limit_)]
  split
  · rw [h.descriptor]
    exact iterate valid h (window p.range)
  · exact ⟨s,0,rfl,.done⟩

end ViveProofs.Renderer.Views.Lanes.Paired
