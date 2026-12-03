-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Run

/-!
# Deciding equality of public service observations

The first execution supplies the initial option domains for the
second one. Each retained row comes from a single configuration
of both runners. A mismatch therefore has an exact reproducer.
-/
namespace Vive.Compiler.Service
open Core Launch
open Runtime.Service (RunOptions)

def Same (a b : Checked) := ∀ cfg, run a cfg = run b cfg
def reports (a b : Checked) (cfg : RunOptions) := (run a cfg,run b cfg)

def samples (a b : Checked) : Profiles {} (reports a b) [] :=
  explore a {} (fun s x _ left =>
    explore b s fun t y sub right =>
      Profiles.single t (x,y) (fun cfg ok => Prod.ext (left cfg (sub cfg ok)) (right cfg ok))) []

private instance : DecidableEq (Result String) := fun a b => by
  cases a <;> cases b <;> simp <;> infer_instance

structure Difference (a b : Checked) where
  cfg : RunOptions
  original : Result String
  prepared : Result String
  source : run a cfg = original
  target : run b cfg = prepared
  different : original ≠ prepared

theorem Difference.witness (c : Difference a b) : run a c.cfg ≠ run b c.cfg := by
  rw [c.source,c.target]
  exact c.different

private def differs (x : Sample (Result String × Result String)) := decide (x.2.1 ≠ x.2.2)

def assess (cs : Profiles {} (reports a b) []) : Except (Difference a b) (PLift (Same a b)) :=
  match hit : cs.values.find? differs with
  | some x =>
    have actual := cs.sampled (List.mem_of_find?_eq_some hit)
    have fail : x.2.1 ≠ x.2.2 := by simpa [differs] using List.find?_some hit
    .error ⟨x.1,x.2.1,x.2.2,congrArg Prod.fst actual,congrArg Prod.snd actual,fail⟩
  | none => .ok ⟨by
      intro cfg
      obtain ⟨x,mem,eq⟩ := cs.complete cfg
      have same := List.find?_eq_none.mp hit _ mem
      simp [differs] at same
      rw [←eq] at same
      exact same⟩

/-- Decide equality of the two public service functions at every option
setting, including arbitrary choices of the denial bank and epoch. -/
def check (a b : Checked) := assess (samples a b)

theorem exact_iff : (check a b).isOk ↔ Same a b := by
  cases check a b with
  | ok h => exact iff_of_true rfl h.down
  | error c => exact iff_of_false Bool.false_ne_true (fun eq => c.witness (eq c.cfg))

/-- Render the launch settings in the command-line order used by the
reproducer. A denial retains its exact bank and epoch. -/
def Launch.arguments (c : RunOptions) : List String :=
  let options := [( !c.allocation, "--allocation-fails"),(!c.branch, "--branch-false"),(!c.channelIO, "--channel-io-error"),
    (c.cancel, "--cancel"),(!c.deliver, "--undelivered"),(!c.ack, "--lost-ack")]
  (options.filterMap fun (on,flag) => if on then some flag else none) ++
    match c.deny with
    | none => []
    | some (bank,epoch) => ["--deny",toString bank,toString epoch]

def Difference.message (d : Difference a b) : String :=
  let command := String.intercalate " " ("--observe" :: arguments d.cfg)
  s!"different results at {command}: {reprStr d.original} / {reprStr d.prepared}"

def compare (a b : Checked) : Result (PLift (Same a b)) := (check a b).mapError Difference.message

end Vive.Compiler.Service
