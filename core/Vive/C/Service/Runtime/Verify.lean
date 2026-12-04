-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Format.Parser
import Vive.C.Service.Runtime.Parser.Lock
import Vive.C.Service.Runtime.Channel
import Vive.C.Service.Runtime.Publication

/-!
# Service contracts from supplied C runtime sources

A certificate couples selected declarations and parsed functions
to their execution on every input state. The observed build also
checks the receipt allocation, append and formatter.
-/
namespace Vive.C.Service.Runtime

def Method.all := [Method.init,.send,.recv,.close,.closed,.matches_,.publish,.acquire,.read]

theorem Method.complete (m : Method) : m ∈ all := by cases m <;> simp [all]

def transition (mode : Bool) : Method → Frame → Result Outcome
  | .init => Channel.open_
  | .send => Channel.send mode
  | .recv => Channel.recv mode
  | .close => Channel.close
  | .closed => Channel.closed
  | .matches_ => Channel.matches_
  | .publish => Publication.publish
  | .acquire => Publication.acquire
  | .read => Publication.read

theorem expected (mode : Bool) (method : Method) : (Programs.expected mode method).run state = transition mode method state := by
  cases method
  case init => exact Channel.init_eq
  case send => exact Channel.send_eq
  case recv => exact Channel.recv_eq
  case close => exact Channel.close_eq
  case closed => exact Channel.closed_eq
  case matches_ => exact Channel.matches_eq
  case publish => exact Publication.publish_eq
  case acquire => exact Publication.acquire_eq
  case read => exact Publication.read_eq

structure Certificate (files : Files) (mode : Bool) where
  lines : Monitor → List String
  selected : ∀ monitor, Parser.select files mode monitor = some (lines monitor)
  journal : mode → Parser.growth (lines .channel) = some .standard
  output : mode → Format.layouts (lines .channel) (lines .publication)
  methods : ∀ op, Parser.read (lines op.monitor) op = some (Programs.expected mode op)

def program (files : Files) (mode : Bool) (method : Method) :=
  (Parser.select files mode method.monitor).bind (Parser.read · method)

theorem Certificate.program (cert : Certificate files mode) (m : Method) :
    Runtime.program files mode m = some (Programs.expected mode m) := by
  rw [Runtime.program,cert.selected]
  exact cert.methods m

def invoke (files : Files) (mode : Bool) (op : Method) (frame : Frame) :=
  (program files mode op).map fun parsed => parsed.run frame

theorem Certificate.invoked (cert : Certificate files mode) (op : Method) (frame : Frame) :
    invoke files mode op frame = some (transition mode op frame) := by
  rw [invoke,cert.program]
  exact congrArg some (expected mode op)

def certify (files : Files) (mode : Bool) : Except String (Certificate files mode) :=
  match channel : Parser.select files mode .channel, publication : Parser.select files mode .publication with
  | none,_ => .error "unrecognized channel header declarations or preprocessor profile"
  | _,none => .error "unrecognized publication header declarations or preprocessor profile"
  | some ch,some pub =>
    let ls (mon : Monitor) := if mon == .channel then ch else pub
    if ok : mode = true → Parser.growth ch = some .standard ∧ Format.layouts ch pub then
      let valid := fun m : Method => decide (Parser.read (ls m.monitor) m = some (Programs.expected mode m))
      if full : Method.all.all valid then
        .ok ⟨ls,by intro mon; cases mon <;> assumption,(fun b => (ok b).1),(fun b => (ok b).2),
          fun m => of_decide_eq_true (List.all_eq_true.mp full m m.complete)⟩
      else
        let missing := Method.all.filter (!valid ·)
        .error ("unrecognized runtime method " ++ String.intercalate ", " (missing.map Method.symbol))
    else .error "unrecognized observed FIFO journal or runtime report"

end Vive.C.Service.Runtime
