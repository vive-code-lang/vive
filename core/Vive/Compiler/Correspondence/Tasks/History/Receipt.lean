-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Captures
import Vive.Compiler.Correspondence.Tasks.Reply.Source

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Scheduler (Activation)
open Scheduling (Side)
open Interleaving (suspend plainCut)
open Prefix (Demand Values)
open Reply (Outcome Buffer signature)
open Partition (Waiting)
open Library (word)

/-- Inputs and output ABI of a worker at its actual launch. -/
structure Assignment (v : Values) (d : Demand) (window : ByteView) (a : Activation) : Prop where
  root : a.stack = []
  role : Waiting d.target window a
  captures : Scalars v d a
  abi : (signature d).accepts a.frame.proc

def Returned.value (t : Returned) (d : Demand) := (signature d).buffer.outcome t.ok t.slots

/-- A lexical account of a completed scope. Every issued pair
    identifies its launch and merge in the same concrete history.
    Each worker has its own complete chronological subtrace on
    its assigned view and scalar snapshots. Denial stops further
    launches while siblings already running reach their returns. -/
inductive Receipt (p : Checked) (v : Values) (log : List Stamp) :
    List Side → List Demand → Option Demand → List ByteView → ByteView → Outcome → Prop where
  | idle : Receipt p v log addr [] none [] last (.values [])
  | foreground (who : Assignment v d last a) (ran : Part p addr log (.active a) reply) :
    Receipt p v log addr [] (some d) [] last (reply.value d)
  | unstarted (site : Parallel.site a.frame.proc a.frame.pc = .ok call)
      (worker : call.right.name = d.target.name) (no : declined a call addr log) :
    Receipt p v log addr (d :: ds) fore (window :: views) last .declined
  | forked (site : Parallel.site a.frame.proc a.frame.pc = .ok call)
      (start : issued a call left right addr log) (who : Assignment v d window right)
      (first : Part p (addr ++ [.left]) log (.active left) x)
      (second : Part p (addr ++ [.right]) log (.active right) y)
      (join : marker addr (suspend a call) call plainCut x y held bank w ∈ log)
      (later : Receipt p v log (addr ++ [.left]) ds fore views last result) :
    Receipt p v log addr (d :: ds) fore (window :: views) last (Reply.combine result (y.value d))

/-- The generated status remains a word at all nested levels. -/
def Coded (buf : Buffer) (slots : Slots) := ∀ i, buf.status = some i → ∃ code, slots[i]? = some (word code)

theorem coded {prev : Buffer} {sig : Reply.Signature} {edge : Reply.Edge}
    (cert : Reply.Reports v ((prev.layout sig).ports n) ((prev.layout sig).expected edge) out)
    (from_ : edge = .joined true true → Coded prev v.left) :
    Coded ((prev.layout sig).buffer n) out := by
  intro i hit
  cases hit
  rw [Reply.Layout.representation] at cert
  have found := cert.head
  cases edge with
  | denied => exact ⟨4,found⟩
  | joined l r =>
    cases l <;> cases r
    · exact ⟨3,found⟩
    · exact ⟨2,found⟩
    · exact ⟨1,found⟩
    · simp only [Reply.Layout.marker,Buffer.layout] at found
      cases pos : prev.status with
      | none => rw [pos] at found; exact ⟨0,found⟩
      | some j =>
        obtain ⟨code,present⟩ := from_ rfl j pos
        refine ⟨code,?_⟩
        simpa [pos,Reply.Atom.get,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,present,Buffer.layout] using found

end Vive.Compiler.Correspondence.Tasks.History
