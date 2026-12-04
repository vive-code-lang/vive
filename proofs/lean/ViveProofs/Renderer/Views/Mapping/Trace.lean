-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Publish

/-! Compose the per-element passages at their actual costs. This
    includes the effects of each helper invocation in order and
    any final failure. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open Core.Reference (Memory ByteView)
open ByteCopy (Locals board)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable {src dst : ByteView} {m : Memory} {i : Nat} {st : Payload} {t : Locals}
variable (c : Check find w p) (a : Inputs w s p j) (start : Closed w s) (b : Bounds p j src dst)
variable (allow : bounded p j.cap) (host : C.ByteIO.Host)

def walk (c : Check find w p) (host : C.ByteIO.Host) (j : Job) := c.method.walk host j c.route.limit.steps

include a start b allow in
theorem trace (n : Nat) (len : i+n = j.size p) (span : Window j src dst m)
    (at_ : Cursor p t i) (same : st.heap = m.regions) (shown : Shown p st) :
    ∃ out, Passage find Packed.portable (walk c host j i n st).steps (running p w s ks t m.regions) out ∧
      Published w ks ((walk c host j i n st).result.bind (p.complete j w s)) out := by
  induction n generalizing i m t st with
  | zero =>
    rw [Nat.add_zero] at len
    rw [len] at at_
    rw [←same]
    exact success c a t start (at_.done b) shown
  | succ n ih =>
    have more : i < j.size p := by omega
    obtain ⟨next,pass,after_⟩ := iteration (ks:=ks) c a b span at_ more allow host
    have unfold_ : walk c host j i (n+1) st = (elem c host j m i).bind (fun (ok,u) =>
        if ok then walk c host j (i+1) n u else ⟨1,some (false,u)⟩) := by
      unfold walk elem
      rw [Method.walk,same]
    rw [unfold_]
    unfold Timed.bind
    generalize (elem c host j m i).result = v at after_ ⊢
    cases after_ with
    | undefined => exact ⟨_,pass,.invalid⟩
    | failure t' valid =>
      obtain ⟨out,end_,result⟩ := failure (ks:=ks) c a t' start valid
      exact ⟨out,pass.then_ end_,result⟩
    | success win at' eq cap_ =>
      obtain ⟨out,end_,result⟩ := ih (by omega) win at' eq cap_
      exact ⟨out,pass.then_ end_,result⟩

theorem nonzero (n) : 0 < (walk c host j i n st).steps := by
  cases n with
  | zero => exact Nat.zero_lt_succ _
  | succ n =>
    have bump : 0 < (c.method.element host j st.heap i c.route.limit.steps).steps := by
      unfold Method.element; split <;> simp [Timed.invalid,Timed.charge] <;> omega
    unfold walk
    rw [Method.walk]
    unfold Timed.bind
    split <;> simp [Timed.charge,bump] <;> omega

include c a b start allow in
theorem replay (span : Window j src dst m) :
    let r := p.finish find host j w ⟨loc,s,m.regions⟩
    0 < r.steps ∧ ∃ out, Passage find Packed.portable r.steps (.go w ⟨p.fallback,s,m.regions⟩ ks) out ∧
      Published w ks r.result out := by
  let origin := ByteCopy.origin w.params.length s
  let head : Payload := ⟨m.regions,none⟩
  have fresh : Cursor p origin 0 := by constructor <;> simp [origin,lo,hi,ByteCopy.origin]
  have no : Shown p head := by intro _ h; contradiction
  have run := trace (ks:=ks) (st:=head) c a start b allow host (j.size p) (by simp) span fresh rfl no
  have begin_ : running p w s ks origin m.regions = .go w ⟨p.fallback,s,m.regions⟩ ks := by
    unfold running point origin
    rw [start]
  rw [begin_] at run
  simp only [Plan.finish,c.plain,c.chosen,c.helper]
  exact ⟨nonzero c host _,run⟩

end ViveProofs.Renderer.Views.Mapping
