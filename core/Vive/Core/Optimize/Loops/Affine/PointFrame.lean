-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Point
import Vive.Core.Optimize.Loops.Affine.Expressions
import Vive.Core.Optimize.Elision.Walk
import Std.Data.HashSet.Lemmas

namespace Vive.Core.Loops.Affine.Point
open Reference Optimizer.Elision
variable {start : Slots}

private theorem collected {es : List Event} (collected_ : es.mapM (writes? p) = some sets)
    (atEvent : e ∈ es) : ∃ ds ∈ sets, writes? p e = some ds := by
  induction es generalizing sets with
  | nil => cases atEvent
  | cons a rest ih =>
    rw [List.mapM_cons] at collected_
    obtain ⟨ws,head,more⟩ := Option.bind_eq_some.mp collected_
    obtain ⟨tail,last,ret⟩ := Option.bind_eq_some.mp more
    cases ret
    rcases List.mem_cons.mp atEvent with rfl|next
    · exact ⟨ws,List.mem_cons_self,head⟩
    · obtain ⟨ds,mem,hit⟩ := ih last next
      exact ⟨ds,List.mem_cons_of_mem _ mem,hit⟩

theorem unchanged (checked : changed? p es = some modified) (atEvent : e ∈ es)
    (fixed : modified.contains i = false) : ∃ ds, writes? p e = some ds ∧ i ∉ ds := by
  obtain ⟨sets,read,rfl⟩ := Option.map_eq_some'.mp checked
  obtain ⟨ds,mem,hit⟩ := collected read atEvent
  refine ⟨ds,hit,fun changed => ?_⟩
  have flat := List.mem_flatten.mpr ⟨ds,mem,changed⟩
  simp [Std.HashSet.contains_ofList,List.contains_iff_mem,flat] at fixed

def assign (s : Slots) (i : Nat) (w : UInt64) := s.set! i (some (.word w))

/-- Earlier points and iterations can be visited in any order. The only
    events available are the same source operations and counter bindings
    as in the selected program. Calls may return arbitrary frames. -/
inductive Visited (p : CheckedProc) (policy : RunPolicy) (es : List Event) (first : Slots) : Slots → Prop where
  | start : Visited p policy es first first
  | op (prior : Visited p policy es first s) (atPC : .site pc ∈ es)
      (edge : RawStep p policy pc s dst t) : Visited p policy es first t
  | counter (prior : Visited p policy es first s) (member : .bind home ∈ es) :
      Visited p policy es first (assign s home w)

theorem Visited.continueWith (earlier : Visited p policy es start s)
    (later : Visited p policy inner s t) (sub : inner ⊆ es) : Visited p policy es start t := by
  induction later with
  | start => exact earlier
  | op _ atPC edge ih => exact .op ih (sub atPC) edge
  | counter _ mem ih => exact .counter ih (sub mem)

theorem op_size (edge : RawStep p policy pc s dst t) : t.size = s.size := by
  cases edge with
  | jump | denied | windowRefused => rfl
  | op _ raw => exact run_size raw
  | scheduled _ event => exact event.size
  | call => simp [restoreArgs_size,moveArgs_size]

theorem Visited.size (past : Visited p policy es start t) : t.size = start.size := by
  induction past with
  | start => rfl
  | counter _ _ ih => simpa [assign,Array.set!_eq_setIfInBounds] using ih
  | op _ _ edge ih => exact (op_size edge).trans ih

private theorem opaque_refusal (op : Op) :
    writes .opaque op false = some [] ∨ writes .opaque op false = writes .opaque op true := by
  cases op <;> try first | exact .inl rfl | exact .inr rfl
  case borrow dst source path =>
    cases path with | mk root _ => cases root <;> exact .inr rfl
  case bank bank =>
    cases bank <;> first | exact .inl rfl | exact .inr rfl
  case call =>
    right
    simp [writes,Frames.callWrites,Frames.opaque,Thunk.get]

private theorem writes_op {p : CheckedProc} {ok : Bool} (site : p.code[pc]? = some (.step op yes no))
    (read : writes? p (.site pc) = some ds) (away : i ∉ ds) :
    ∃ ws, Optimizer.Elision.writes .opaque op ok = some ws ∧ i ∉ ws := by
  unfold writes? at read
  obtain ⟨_,same,read⟩ := Option.bind_eq_some.mp read
  cases Option.some.inj (site.symm.trans same)
  cases ok with
  | true => exact ⟨ds,read,away⟩
  | false =>
    rcases opaque_refusal op with empty | same
    · exact ⟨[],empty,by simp⟩
    · exact ⟨ds,same.trans read,away⟩

theorem op_keeps (edge : RawStep p policy pc s dst t) (shape : p.decl.slots.length ≤ s.size)
    (read : writes? p (.site pc) = some ds) (away : x.slot ∉ ds) :
    values t x = values s x := by
  cases edge with
  | jump | denied | windowRefused => rfl
  | op code raw =>
    obtain ⟨_,h,keep⟩ := writes_op code read away
    exact (Edge.op raw shape).1 _ h x keep
  | scheduled code event =>
    obtain ⟨_,h,keep⟩ := writes_op code read away
    exact (Edge.scheduled (len := p.decl.slots.length) event).1 _ h x keep
  | call code ok _ =>
    obtain ⟨_,h,keep⟩ := writes_op (ok := ok) code read away
    exact (opaque_call (types := ‹List Ty›) (len := p.decl.slots.length)).1 _ h x keep

theorem Visited.keeps (past : Visited p policy es start t) (shape : p.decl.slots.length ≤ start.size)
    (checked : changed? p es = some modified) (fixed : modified.contains x.slot = false) :
    values t x = values start x := by
  induction past with
  | start => rfl
  | op prev atPC edge ih =>
    obtain ⟨_,read,away⟩ := unchanged checked atPC fixed
    exact (op_keeps edge (by rwa [prev.size]) read away).trans ih
  | counter _ member ih =>
    obtain ⟨_,read,away⟩ := unchanged checked member fixed
    cases read
    exact (values_eq (Range.set_other _ _ _ away)).trans ih


@[simp] theorem Env.write_get (env : Env) (i j : Nat) (v : Option Index) :
    (env.write i v).get j = if i = j then v else env.get j := by
  by_cases h : i = j <;> simp [Env.get,Env.write,Std.HashMap.getElem?_insert,h]

@[simp] theorem Env.clear_get (env : Env) (js : List Nat) (i : Nat) :
    (env.clear js).get i = if i ∈ js then none else env.get i := by
  induction js generalizing env with
  | nil => simp [Env.clear]
  | cons j js ih =>
    change ((env.write j none).clear js).get i = _
    rw [ih,Env.write_get]
    by_cases hit : i ∈ js <;> simp [hit,eq_comm]

def Env.Holds (env : Env) (coord origin : Nat → Nat) (s : Slots) :=
  ∀ i v, env.get i = some v → (Range.word s i).toUInt64 = (v.eval coord origin).toUInt64

theorem Env.Holds.operand (held : Env.Holds env coord origin s)
    (expr : env.read x = some idx) (raw : readArg s x = .ok w) :
    w = (idx.eval coord origin).toUInt64 := by
  cases x with
  | lit => cases raw; cases expr; simp [Index.eval]
  | reg i => simpa [Range.seen raw] using held i _ expr

private theorem word_same (same : values t (.word i) = values s (.word i)) :
    Range.word t i = Range.word s i := Int.ofNat.inj same

theorem Visited.known (past : Visited p policy (events r) start t)
    (shape : p.decl.slots.length ≤ start.size) (checked : changed? p (events r) = some modified)
    (known : ∀ i w, r.constants.lookup i = some w → Range.word start i = w.toNat) :
    Env.Holds (initial r modified) coord (Range.word start) t := by
  intro i v hit
  simp [initial,Env.get] at hit
  obtain ⟨untouched,hit⟩ := hit
  rw [word_same (past.keeps shape checked (x := .word i) untouched)]
  cases c : r.constants.lookup i <;> simp [c] at hit <;> subst v
  · simp [Index.eval]
  · simp [Index.eval,known i _ c]

theorem Env.Holds.forget (held : Env.Holds env coord origin s)
    (past : Visited p policy es s t) (shape : p.decl.slots.length ≤ s.size)
    (checked : changed? p es = some modified) : Env.Holds (env.forget modified) coord origin t := by
  intro i v here
  rw [Env.forget,Env.clear_get] at here
  split at here <;> try contradiction
  rename_i fixed
  rw [word_same (past.keeps shape checked (x := .word i) (by simpa [Variable.slot,Std.HashSet.mem_iff_contains] using fixed))]
  exact held i v here

private theorem word_set (fits : i < s.size) : (Range.word (assign s i v) i).toUInt64 = v := by
  have eq : Range.word (assign s i v) i = v.toNat := Int.ofNat.inj (assigned fits v)
  simp [eq]

theorem Env.Holds.coordinate (held : Env.Holds env coord origin s)
    (fits : i < s.size) : Env.Holds (env.put i (.coordinate axis)) coord origin
      (assign s i (coord axis).toUInt64) := by
  intro j v here
  by_cases same : i = j
  · subst j; simp [Env.put] at here; subst v
    simp [word_set fits,Index.eval,Index.coordinate]
  · rw [show Range.word (assign s i _) j = Range.word s j from
        Range.word_eq (Range.set_other _ _ _ (by simp [Ne.symm same]))]
    exact held j v (by simpa [Env.put,same] using here)

private theorem computed (held : Env.Holds env coord origin s) (limit : ∀ i, coord i < 2^64)
    (fits : i < s.size) (raw : runOp policy s m op = .ok out) (hit : result? env op = some (i,v)) :
    (Range.word out.slots i).toUInt64 = (v.eval coord origin).toUInt64 := by
  unfold result? at hit
  split at hit <;> try contradiction
  · obtain ⟨_,read,done⟩ := Option.bind_eq_some.mp hit
    cases done
    obtain ⟨w,word,ret⟩ := Result.bind_ok raw
    cases ret
    exact (word_set fits).trans (held.operand read word)
  · obtain ⟨l,left,more⟩ := Option.bind_eq_some.mp hit
    obtain ⟨r,right,more⟩ := Option.bind_eq_some.mp more
    obtain ⟨idx,joined,done⟩ := Option.bind_eq_some.mp more
    cases done
    obtain ⟨a,x,more⟩ := Result.bind_ok raw
    obtain ⟨b,y,done⟩ := Result.bind_ok more
    cases done
    change (Range.word (assign _ _ _) _).toUInt64 = _
    rw [word_set fits,held.operand left x,held.operand right y]
    exact Index.binary_eval limit joined


theorem Env.Holds.next (held : Env.Holds env coord origin s) (limit : ∀ i, coord i < 2^64)
    (shape : p.decl.slots.length ≤ s.size) (edge : RawStep p policy pc s dst t)
    (site : p.code[pc]? = some (.step op yes no)) (changes : writes? p (.site pc) = some ds) :
    Env.Holds (advance p.decl.slots.length env op ds) coord origin t := by
  intro i v hit
  have kept (h : (if ds.contains i then none else env.get i) = some v) :
      (Range.word t i).toUInt64 = (v.eval coord origin).toUInt64 := by
    split at h <;> try contradiction
    rename_i away
    rw [word_same (op_keeps edge shape changes (x := .word i) (by simpa [Variable.slot] using away))]
    exact held i v h
  cases result : result? env op with
  | none => exact kept (by simpa [advance,result] using hit)
  | some pair =>
    obtain ⟨j,x⟩ := pair
    by_cases inside : j < p.decl.slots.length ∧ j = i
    · rcases inside with ⟨fit,rfl⟩
      simp [advance,result,fit,Env.put] at hit
      subst v
      cases edge with
      | op atPC raw =>
        cases Option.some.inj (site.symm.trans atPC)
        exact computed held limit (by omega) raw result
      | jump code | windowRefused code | call code _ _ =>
        cases Option.some.inj (site.symm.trans code) <;> contradiction
      | denied code why =>
        cases Option.some.inj (site.symm.trans code)
        cases why <;> contradiction
      | scheduled code event =>
        cases Option.some.inj (site.symm.trans code)
        cases event <;> contradiction
    · apply kept
      by_cases fit : j < p.decl.slots.length
      · have diff : j ≠ i := fun h => inside ⟨fit,h⟩
        simpa [advance,result,fit,Env.put,diff] using hit
      · simpa [advance,result,fit] using hit

end Vive.Core.Loops.Affine.Point
