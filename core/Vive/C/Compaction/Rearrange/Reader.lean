-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Worker

/-! The worker reader compares the complete C signature, locals,
initial jump and ordered blocks with a program whose loop we verify. -/
namespace Vive.C.Compaction
open Scalar (Place Expr)
open Objects (Variable)

structure Profile where
  params : List Variable
  locals : List Variable
  blocks : List (String × Instruction)

structure Form (w : Worker) (p : Profile) : Prop where
  params : w.params = p.params
  locals : w.locals = p.locals
  entry : w.entry = "L0"
  body : w.blocks = p.blocks

def Profile.certify (p : Profile) (w : Worker) : Option (PLift (Form w p)) :=
  if h : w.params = p.params ∧ w.locals = p.locals ∧ w.entry = "L0" ∧ w.blocks = p.blocks then
    some ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩ else none

theorem Form.fetch (f : Form w p) : w.fetch label = p.blocks.lookup label := by rw [Scalar.Worker.fetch,f.body]

namespace Rearrange

def a0 := Place.deref (.name "a0")
def a1 := Place.name "a1"
def a2 := Place.name "a2"
def a3 := Place.name "a3"
def s3 := Place.name "s3"
def s4 := Place.name "s4"
def s5 := Place.name "s5"
def word (id : String) : Variable := ⟨"uint64_t",id,false,false⟩
def buffer : Variable := ⟨"vv_buffer","a0",true,false⟩

def load (p : Place) := Expr.load (.outer p)
def one := Expr.literal .u64 1
def comparison (op : Scalar.Binary) (x y : Place) := Operation.compare op (load x) (load y)
def increment := Operation.binary s4 .add (load s4) one
def decrement (src : Place) := Operation.binary s5 .sub (load src) one
def swap (e : Exchange) := Operation.swap ⟨a0,s4,s5,e⟩

def reverse (e : Exchange) (ordered := false) : Profile where
  params := [buffer,word "a1",word "a2"]
  locals := [word "s3",word "s4",word "s5"]
  blocks :=
    [("L0",.test (.len s3 a0) "L1" "L1"),("L1",if ordered then .jump "L2" else .test (comparison .le a1 a2) "L2" "L13"),
    ("L2",.test (comparison .le a2 s3) "L3" "L13"),("L3",.test (comparison .eq a1 a2) "L4" "L5"),
    ("L4",.ret true),("L5",.test (.copy s4 a1) "L6" "L6"),("L6",.test (decrement a2) "L7" "L7"),
    ("L7",.test (comparison .lt s4 s5) "L8" "L12"),("L8",.test (swap e) "L9" "L13"),
    ("L9",.test increment "L10" "L10"),("L10",.test (decrement s5) "L11" "L11"),("L11",.jump "L7"),
    ("L12",.ret true),("L13",.ret false)]

def half (x y : Place) : List Argument := [.addr a0,.value x,.value y]

def rotate (child : String) : Profile where
  params := [buffer,word "a1",word "a2",word "a3"]
  locals := [word "s4"]
  blocks :=
    [("L0",.test (.len s4 a0) "L1" "L1"),("L1",.test (comparison .le a1 a2) "L2" "L10"),
    ("L2",.test (comparison .le a2 a3) "L3" "L10"),("L3",.test (comparison .le a3 s4) "L4" "L10"),
    ("L4",.test (comparison .eq a1 a2) "L9" "L5"),("L5",.test (comparison .eq a2 a3) "L9" "L6"),
    ("L6",.apply_ child (half a1 a2) "L7" "L10"),("L7",.apply_ child (half a2 a3) "L8" "L10"),
    ("L8",.apply_ child (half a1 a3) "L9" "L10"),("L9",.ret true),("L10",.ret false)]

abbrev Reverses (w : Worker) (e : Exchange) (ordered := false) := Form w (reverse e ordered)

structure Rotation (lookup : Lookup) (w : Worker) (e : Exchange) where
  child : Worker
  form : Form w (rotate child.name)
  link : lookup child.name = some child
  reverses : Reverses child e

end Rearrange
end Vive.C.Compaction
