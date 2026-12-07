-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StoredWordBounds
import Vive.Core.CallFrameProof

/-! Validate a particular comparison threshold. The general word
    analysis rounds upper bounds on backedges. Here a single bit per
    path records whether an earlier edge established a sufficient
    bound for one slot and all subsequent operations retained it.
    A stronger comparison on an alternative path also suffices. -/
namespace Vive.Core.StoredWord.Threshold
open Reference Analysis.Reachable

private def gains (i limit : Nat) (op : Op) (ok : Bool) :=
  (learned (.unknown 0) op ok).any fun (slot,cap) => i == slot && cap ≤ limit

private def preserves (i : Nat) (op : Op) (ok : Bool) := match op with
  | .call _ _ args _ => !args.contains i
  | _ => CallFrame.keeps {} i ok op

private def after (i limit : Nat) (prior : Bool) (op : Op) (ok : Bool) :=
  gains i limit op ok || (prior && preserves i op ok)

private def successors (q : CheckedProc) (i limit : Nat) (src : Nat × Bool) : Result (List (Nat × Bool)) :=
  match q.code[src.1]? with
  | some (.jump dst) => .ok [(dst,src.2)]
  | some (.step op yes no) => .ok [(yes,after i limit src.2 op true),(no,after i limit src.2 op false)]
  | _ => .ok []

def bounded (q : CheckedProc) (pc i limit : Nat) :=
  (reachableFromRoots [(0,false)] (successors q i limit)).toOption.any fun xs => !(xs.contains (pc,false))

private abbrev Path (q : CheckedProc) (i limit pc : Nat) (seen : Bool) :=
  Reach [(0,false)] (successors q i limit) (pc,seen)

variable {q : CheckedProc} {i limit pc : Nat} {s t : Slots}

private theorem updated (old : Path q i limit pc prior) (valid : prior = true → Range.word s i ≤ limit)
    (site : q.code[pc]? = some (.step op y n)) (gain : gains i limit op ok → Range.word t i ≤ limit)
    (keep : preserves i op ok → t[i]? = s[i]?) :
    ∃ flag, Path q i limit (if ok then y else n) flag ∧ (flag = true → Range.word t i ≤ limit) := by
  refine ⟨after i limit prior op ok,?_,?_⟩
  · let next := [(y,after i limit prior op true),(n,after i limit prior op false)]
    exact .step (children := next) old (by simp [successors,site,next]) (by cases ok <;> simp [next])
  · intro h
    rcases Bool.or_eq_true_iff.mp h with got | held
    · exact gain got
    obtain ⟨yes,same⟩ := Bool.and_eq_true_iff.mp held
    simpa [Range.word,readArg,liveAt,keep same] using valid yes

private theorem gain (raw : runOp policy s m op = .ok out) (new_ : gains i limit op out.ok) :
    Range.word out.slots i ≤ limit := by
  cases h : learned (.unknown 0) op out.ok with
  | none => simp [gains,h] at new_
  | some pair =>
    obtain ⟨k,v⟩ := pair
    have eq : i = k ∧ v ≤ limit := by simpa [gains,h] using new_
    rw [eq.1]
    exact Nat.le_trans (learned_initial raw h) eq.2

private theorem kept (raw : runOp policy s m op = .ok out) (same : preserves i op out.ok) : out.slots[i]? = s[i]? := by
  unfold preserves at same
  split at same
  · cases raw
  · exact CallFrame.primitive_frame raw same

private theorem reached (trace : Analysis.Visit (RawStep q policy) entry_ pc s) :
    ∃ flag, Path q i limit pc flag ∧ (flag = true → Range.word s i ≤ limit) := by
  induction trace with
  | entry => exact ⟨false,.root (.head _),by simp⟩
  | next _ step prev =>
    obtain ⟨b,at_,valid⟩ := prev
    cases step with
    | jump hit => exact ⟨b,.step (children := [(_,b)]) at_ (by simp [successors,hit]) (.head _),valid⟩
    | op hit raw => exact updated at_ valid hit (gain raw) (kept raw)
    | denied hit why => exact updated (ok := false) at_ valid hit (by cases why <;> intro h <;> contradiction) (fun _ => rfl)
    | scheduled hit event =>
      exact updated at_ valid hit (by cases event <;> intro h <;> contradiction)
        (by cases event <;> intro h <;> first | rfl | contradiction)
    | windowRefused hit => exact updated (ok := false) at_ valid hit (fun h => by contradiction) (fun _ => rfl)
    | call hit ok out =>
      exact updated at_ valid hit (fun h => by contradiction) (fun h => Range.call_other _ out _ i (by simpa [preserves] using h))

theorem bound (proof : bounded q pc i limit) (trace : Analysis.Visit (RawStep q policy) start pc s)
    (read : readArg s (.reg i) = .ok x) : x.toNat ≤ limit := by
  cases result : reachableFromRoots [(0,false)] (successors q i limit) with
  | error _ => simp [bounded,result,Except.toOption] at proof
  | ok rows =>
    obtain ⟨flag,visit,valid⟩ := reached (i := i) (limit := limit) trace
    cases flag
    · have mem := ((reachableFromRoots_exact result).2.1 _).mpr visit
      simp [bounded,result,Except.toOption,mem] at proof
    · rw [←Range.seen read]; exact valid rfl

private def lower (u : UInt64) := if u = 0 then 0 else u-1

private def capFor (cmp : Cmp) (flip : Bool) (v : UInt64) :=
  if cmp = (if flip then .lt else .le) then v else lower v

def decision (q : CheckedProc) (pc : Nat) (cmp : Cmp) : Arg → Arg → Option Bool
  | .reg i,.lit v =>
    let cap := capFor cmp false v
    if bounded q pc i cap.toNat then cmp.onIntervals 0 cap v v else none
  | .lit v,.reg i =>
    let cap := capFor cmp true v
    if bounded q pc i cap.toNat then cmp.onIntervals v v 0 cap else none
  | _,_ => none

theorem decides (ok : decision q pc cmp x y = some flag) (trace : Analysis.Visit (RawStep q policy) start pc s)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) : cmp.eval a b = flag := by
  unfold decision at ok
  split at ok
  · cases right
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i hit
    exact cmp.onIntervals_sound UInt64.zero_le (UInt64.le_iff_toNat_le.mpr (bound hit trace left)) UInt64.le_rfl UInt64.le_rfl ok
  · cases left
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i hit
    exact cmp.onIntervals_sound UInt64.le_rfl UInt64.le_rfl UInt64.zero_le (UInt64.le_iff_toNat_le.mpr (bound hit trace right)) ok
  · contradiction

end Vive.Core.StoredWord.Threshold
