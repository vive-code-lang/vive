-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Algebra.Walk
import Vive.Core.Reference.Library.WordSet.Read.Reader

/-! Check the actual cursor, membership, restoration and pass-switch
    workers called by each path through the selected loop. -/
namespace Vive.Core.Reference.Library.WordSet.Algebra.Walk
open Adapter
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K] {p : Checked} {q : CheckedProc}
private def input (x : Part) : Frame := #[x.symbol,.vacant]
private def result (x : Part) : Frame := #[.vacant,x.symbol]
private def probing (ret : Symbol Mark Part) : Frame := #[.object (.ref other),.object (.ref (.atom .key)),ret]
private abbrev Step (K) [Key K] [QueryKey K] [DecidableEq K] (p q m b f) :=
  Summary (world K (.visit m b)) p (entry (world K (.visit m b)) q f) 0
private def scan (m b) (c : Implementation (Adapter.Visit.call ∘ SetScan.Request.visit) p q) :
    Step K p q m b (input (cursor .offset)) :=
  ⟨b.isSome,if b.isSome then result held else input (cursor .next),0,c.cost,false,fun w => by
    let x := w.val.1
    have bound : x.source.hit.1≤x.cost := by rw [x.physical];exact Nat.le_add_right ..
    have r := (c.executes x.source).extend (c.cost.mono bound)
    have eq : x.source.visit.hit=x.live := x.active
    cases b with
    | some a =>
      have yes : x.live := (hit w.property.2).1
      simp only [Function.comp_apply,Adapter.Visit.call,eq,yes,if_true,payload yes] at r
      exact r
    | none =>
      have no : ¬x.live := miss w.property.2
      simp only [Function.comp_apply,Adapter.Visit.call,eq,Bool.eq_false_iff.mpr no,exhausted no] at r
      exact r,by intro a;contradiction⟩

private def resume (m b) (c : Implementation SetScan.Owning.resume p q) :
    Step K p q m (some b) (input held) :=
  ⟨true,result (cursor .next),0,c.cost,false,fun w => by
    let x := w.val.1
    have yes : x.live := (hit w.property.2).1
    have r := (c.executes ⟨x.source,(x.active).trans yes⟩).extend (c.cost.mono (Nat.zero_le x.cost))
    simp only [SetScan.Owning.resume,payload yes,Cursor.next] at r
    exact r,by intro a;contradiction⟩

private def probe (m b) (h : m≠Mode.union) (c : Implementation (Read.spec (K:=K) .contains) p q) :
    Step K p q m (some b) (probing .vacant) :=
  ⟨true,probing (.word (.lit (Read.flag b))),0,c.cost,false,fun w => by
    let x := w.val.1
    have mode : x.mode=m := w.property.1
    obtain ⟨yes,eq⟩ := hit (x:=x) w.property.2
    have bound : x.query.work≤x.cost := by simp [Cursor.cost,yes,mode,h]
    have r := (c.executes x.query).extend (c.cost.mono bound)
    have flag : x.query.has=b := eq
    simp only [Read.spec,Read.body,flag] at r
    exact r,by intro a;contradiction⟩

private def close (m) (c : Implementation (SetScan.Owning.edge false) p q) :
    Step K p q m none (input (cursor .next)) :=
  ⟨true,result owner,0,c.cost,false,fun w => by
    let x := w.val.1
    exact (c.executes x.advance.source).extend (c.cost.mono (Nat.zero_le x.cost)),by intro a;contradiction⟩
private def begin_ (m) (c : Implementation (SetScan.Owning.edge true) p q) :
    Step K p q m none (input other) :=
  ⟨true,result fresh,0,c.cost,false,fun w => by
    let x := w.val.1
    have r := (c.executes x.turn.source).extend (c.cost.mono (Nat.zero_le x.cost))
    have eq : x.turn.source.t.owner=x.right.owner := Table.physical_owner x.dst
    simp only [SetScan.Owning.edge,if_true,SetScan.Table.cursor,eq] at r
    exact r,by intro a;contradiction⟩

variable [Hash.Select K] [Find.Compare K]
private def worker (p : Checked) : (k : Phase) → Summarize (world K k) p
  | .enter => fun _ _ _ => none
  | .visit m b => fun q f n => do
    if h : f=input (cursor .offset) ∧ n=0 then
      let c ← SetScan.Walk.visit? p q
      return h.1 ▸ h.2 ▸ scan m b c
    match b with
    | some a =>
      if h : f=input held ∧ n=0 then
        let c ← SetScan.Owning.resume? p q
        return h.1 ▸ h.2 ▸ resume m a c
      if h : f=probing .vacant ∧ n=0 ∧ m≠.union then
        let c ← Read.certify? .contains p q
        return h.1 ▸ h.2.1 ▸ probe m a h.2.2 c
      none
    | none =>
      if h : f=input (cursor .next) ∧ n=0 then
        let c ← SetScan.Owning.edge? false p q
        return h.1 ▸ h.2 ▸ close m c
      if h : f=input other ∧ n=0 then
        let c ← SetScan.Owning.edge? true p q
        return h.1 ▸ h.2 ▸ begin_ m c
      none
private def path (p : Checked) (k) : Reader (world K k) p where
  primitive := structured? (env k)
  worker := worker p k
private def checker (p : Checked) : Flow.Flexible (scheme K) p := ⟨phases,covers,path p,sound⟩
private def price (rate : Nat) : Cost := ⟨rate,rate⟩
omit [Hash.Select K] [Find.Compare K] in
private theorem run (c : Flow.Proof (scheme K).invariant p q) (vac : VacantLocals q 12) (x : Cursor K) :
    (spec x).runs p q ((price c.rate).bound x.run.2) := by
  have r := c.runs (entered x)
  have eq : (scheme K).invariant.potential (entered x)=1+x.run.2 := rfl
  rw [eq,Nat.mul_add,Nat.mul_one] at r
  unfold Call.runs
  rw [Machine.frame,entry_vacant_locals vac]
  exact r
private def loop? (p : Checked) (q : CheckedProc) : Option (Implementation (spec (K:=K)) p q) := do
  if v : VacantLocals q 12 then
    let c ← (checker (K:=K) p).certify? q
    return ⟨price c.rate,run c v⟩
  none
def certify? (p : Checked) (q : CheckedProc) : Option (Implementation (spec (K:=K)) p q) :=
  Adapter.Visit.certify? Cursor.visit (loop? p) q
end Vive.Core.Reference.Library.WordSet.Algebra.Walk
