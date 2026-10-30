import Vive.Memory

namespace Vive.Memory.Examples

private def view (start len : Nat) (m : Mode := .write) : Loan := ⟨⟨0, start, len⟩, m⟩
private def put (n : Nat) : Program := .access ⟨0, .store n⟩
private def get (i : Nat) : Program := .access ⟨i, .load⟩

-- The two children of the nested fork write cells 2 and 3. The parent rereads
-- cell 3 only after the outer fork joins. One sibling holds a zero-length view.
private def nested : Program :=
  .seq (.fork (view 2 2) (.fork (view 2 1) (put 11) (view 3 1) (put 22))
              (view 3 0) .skip)
       (get 1)

example : nested.checkRoot #[4] (view 2 2) = true := by decide
example : nested.checkRoot #[3] (view 2 2) = false := by decide
example : (.fork (view 1 3 .read) (get 2) (view 2 2 .read) (get 1) : Program).checkRoot
    #[5] (view 1 4) = true := by decide

-- An exclusive parent cannot be used as a sibling of the child that edits its cell.
example : (.fork (view 2 2) (get 1) (view 3 1) (put 1) : Program).checkRoot
    #[4] (view 2 2) = false := by decide
-- A wider allocation table gives no authority to manufacture a loan into another block.
example : (.fork ⟨⟨1, 0, 1⟩, .write⟩ (put 1) (view 0 0) .skip : Program).checkRoot
    #[4, 4] (view 0 4) = false := by decide
example : (.fork (view 2 2) (put 1) (view 4 0) .skip : Program).checkRoot
    #[4] (view 2 2 .read) = false := by decide
example : (get 2).checkRoot #[20] (view 2 2) = false := by decide
example : (view 2 2).span.split? 3 = none := by decide

-- Bypassing the alias check lets scheduling order change the observed word.
private def aliasResult (first second : Nat) :=
  (run? #[4] (fun _ => 0)
    [⟨(view 2 2).span.addr 1, .store first⟩,
     ⟨(view 3 1).span.addr 0, .store second⟩]).map (fun mem => mem (0, 3))

example : aliasResult 11 22 = some 22 ∧ aliasResult 22 11 = some 11 := by decide
example : (run? #[3] (fun _ => 0) [⟨(0, 3), .load⟩]).isNone = true := by decide

-- An empty block may sit at the exclusive end of an 8-bit address space.
private def adjacent : Placement := ⟨#[1, 1, 0], fun i => 248 + 4 * i, 4, 256⟩
example : adjacent.valid ∧ adjacent.byte (1, 0) 3 = 255 := by decide

-- Distinct logical IDs alone do not protect the ABI from overlapping base pointers.
private def overlay : Placement := ⟨#[1, 1], fun _ => 20, 4, 256⟩
example : ¬ overlay.valid ∧ overlay.byte (0, 0) 3 = overlay.byte (1, 0) 3 := by decide

-- An unchecked length can carry an element address across the machine word boundary.
private def wrap : Placement := ⟨#[2], fun _ => 252, 4, 256⟩
example : ¬ wrap.valid ∧ BitVec.ofNat 8 (wrap.byte (0, 1) 0) = 0 := by decide

end Vive.Memory.Examples
