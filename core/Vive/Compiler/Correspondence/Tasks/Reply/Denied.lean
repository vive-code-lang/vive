-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Reply.Outcome

namespace Vive.Compiler.Correspondence.Tasks.Reply
open Core Reference

open Partition (Gate Tree Parts Inputs original supplied view)
open Interleaving.Schedule (run run_append)
open Interleaving (noGrants)
open Calls (stage)
open Library (word)

def Buffer.unstarted (b : Buffer) (slots : Slots) :=
  ∃ i, b.status = some i ∧ slots[i]? = some (word 4)

theorem Reports.unstarted {s : Layout} (h : Reports v (s.ports n) (s.expected .denied) out) :
    (s.buffer n).unstarted out := by
  rw [Layout.representation] at h
  exact ⟨_,rfl,h.head⟩

/-- At denied admission the projection returns a launch marker,
    restores the descriptor and preserves the original memory. -/
theorem Projection.declines {g : Gate p q dir rest.size} (x : Projection g layout)
    (wide : parent.length < UInt64.size) (valid : pivot ≤ parent.length)
    (denied : policy.admitParallel = false) :
    let a := original q (supplied parent pivot.toUInt64 rest) stack banks saved
    ∃ clocks bs w out, run p cfg policy (.active a) world clocks =
        .ok (.active (stage a bs 4 out),w) ∧
      (layout.buffer (rest.size+2)).unstarted out ∧ out[0]? = some (view parent) ∧ w.memory = world.memory := by
  let a := original q (supplied parent pivot.toUInt64 rest) stack banks saved
  obtain ⟨b,v,arrives,mem⟩ := g.calling (stack := stack) (banks := banks) (saved := saved)
    (i := 0) (j := 0) (m := 0) (n := 0) (world := world) (cfg := cfg) (policy := policy) wide valid
  let ticks := List.replicate (x.replies.footer .denied).val 0
  obtain ⟨bs,out,run_,fields,root⟩ := x.resumes (edge := .denied) (a := a) (base := parent) (pivot := pivot)
    (banks := b) (first := 0) (last := 0) (cfg := cfg) (policy := policy) (w := v)
    (values := ⟨#[],#[]⟩) (lb := #[]) (rb := #[]) (ticks := ticks) rfl denied (List.length_replicate ..)
  refine ⟨[0,0,0,0] ++ ((0 :: ticks) ++ [0]),bs,v,out,?_,fields.unstarted,root,mem⟩
  rw [run_append,arrives]
  exact run_

theorem Chain.declines {shape : Tree p dir jobs fore q n} {buf : Buffer}
    (h : Chain shape replies finish buf) (ne : jobs ≠ []) (wide : parent.length < UInt64.size)
    (parts : Parts dir parent pivots views remaining) (inputs : Inputs jobs fore n parent args pivots)
    (denied : policy.admitParallel = false) :
    let a := original q args stack banks saved
    ∃ ticks bs w out, run p cfg policy (.active a) world ticks = .ok (.active (stage a bs 4 out),w) ∧
      q.code[4]? = some (.ret true) ∧ buf.unstarted out ∧ out[0]? = some (view parent) ∧ w.memory = world.memory := by
  cases h with
  | idle | front => contradiction
  | node gate _ _ response =>
    have count := inputs.count
    cases pivots with
    | nil => simp at count
    | cons cut cs =>
      obtain ⟨rest,len,rfl⟩ := inputs.extract
      cases len
      cases parts with
      | child fit _ =>
        obtain ⟨clocks,bs,w,out,ran,returned⟩ := response.declines (world := world) (stack := stack)
          (banks := banks) (saved := saved) (cfg := cfg) wide fit denied
        exact ⟨clocks,bs,w,out,ran,gate.helper.site 4,returned⟩

end Vive.Compiler.Correspondence.Tasks.Reply
