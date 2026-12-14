-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Sites.Releases
import ViveProofs.Diagnostics.Sites.Segments

/-! Lifetime elaboration preserves the complete operation/row stream
    at its original positions and appends the release chains in order. -/
namespace ViveProofs.Diagnostics.Sites.Loans
open Vive.Core Check.LoanLiveness

def chain (p : Plan) (d : Proc) (pc : Nat) (ins : Instr) : List Row :=
  match ins with
  | .step op yes no =>
    let site := d.body[pc]!.location
    let u := p.info[pc]!
    releases p site (ended p pc yes u.yes) ++
      (if p.canRefuse op then releases p site (ended p pc no u.no) else [])
  | _ => []

theorem insert {ops : Array Instr} {ls : Array Line} (p : Plan) (d : Proc) {pc : Nat}
    (aligned : ops.size = ls.size) (prior : (view ops ls)[pc]? = some (pair ins line)) :
    Added (ops,ls) (p.insert d pc ins ops ls) (chain p d pc ins) := by
  cases ins with
  | ret | jump | fault => exact .refl aligned
  | step op yes no =>
    let u := p.info[pc]!
    let a := p.edge d pc yes u.yes ops ls
    let b := if p.canRefuse op then p.edge d pc no u.no a.2.1 a.2.2
      else if yes != no && p.first.contains pc then (no,a.2) else a
    have first := edge p d pc yes u.yes aligned
    have both : Added (ops,ls) b.2 (chain p d pc (.step op yes no)) := by
      dsimp only [b,chain]
      split
      · exact first.then_ (edge p d pc no u.no first.1)
      · rw [List.append_nil]
        split <;> exact first
    exact both.retarget (ins := .step op a.1 b.1) (get_action (both.get prior))

private abbrev Frame := MProd (Array Line) (Array Instr)

private def image (s : Frame) : Body := (s.2,s.1)

theorem applied (p : Plan) (aligned : code.size = d.body.size) :
    let out := p.apply d code
    Added (code,d.body) (out.2,out.1.body) ((List.range code.size).flatMap fun pc => chain p d pc code[pc]!) := by
  simp only [Plan.apply,Std.Range.forIn'_eq_forIn'_range',List.forIn'_pure_yield_eq_foldl,
    Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Id.run,pure_bind]
  rw [List.range_eq_range',← attached]
  apply collect image (before := [])
  · exact .refl aligned
  rintro ⟨ls,ops⟩ pre ⟨pc,hit⟩ app
  have valid : pc < code.size := by simpa using hit
  have has := get (getElem?_pos code pc valid) (getElem?_pos d.body pc (aligned ▸ valid))
  have retained := app.get has
  simp only [getElem!_pos code pc valid]
  exact insert p d app.1 retained

def steps (callees : Std.HashMap String Proc) (quiet : Std.HashSet String) (d : Proc) (code : Array Instr) (pc : Nat) :=
  if !needsPlan (canRefuse quiet) d code then [] else chain (plan callees quiet d code) d pc code[pc]!

theorem elaborated {d : Proc} (aligned : code.size = d.body.size) (callees quiet) :
    let out := elaborate callees quiet d code
    Added (code,d.body) (out.2,out.1.body) ((List.range code.size).flatMap (steps callees quiet d code)) := by
  unfold elaborate steps
  split
  · rw [List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)]
    exact Added.refl (a := (code,d.body)) aligned
  · exact applied _ aligned

end ViveProofs.Diagnostics.Sites.Loans
