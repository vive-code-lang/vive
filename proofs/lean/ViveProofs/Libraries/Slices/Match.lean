-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Equal
import ViveProofs.Libraries.Slices.Words
import ViveProofs.Libraries.Slices.Contains
import ViveProofs.Libraries.Slices.Sorted

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

inductive Match where
  | equal
  | same
  | contains
  | find
  | sorted
  | check (side : Edge)
  | strip (side : Edge)
  deriving DecidableEq

namespace Match

def name : Match → String
  | .equal => "slice_equal_words"
  | .same => "slice_equal"
  | .contains => "slice_contains"
  | .find => "slice_find"
  | .sorted => "slice_is_sorted"
  | .check .front => "slice_starts_with"
  | .check .back => "slice_ends_with"
  | .strip .front => "slice_strip_prefix"
  | .strip .back => "slice_strip_suffix"

def matching : List Match := [.equal,.contains,.find,.check .front,.check .back,.strip .front,.strip .back]
def comparing : List Match := [.sorted,.same]

def all := matching ++ comparing

theorem complete (op : Match) : op ∈ all := by
  cases op with
  | check side | strip side => cases side <;> simp [all,matching,comparing]
  | _ => simp [all,matching,comparing]

def signatures (rs : List Record) (ty : Ty) : Match → List (List Ty)
  | .equal => [[.slice .word,.slice .word,.boolean]]
  | .same => [[.slice ty,.slice ty,.boolean]]
  | .contains => [[.slice ty,.ref ty,.boolean]]
  | .find => Contains.positions rs ty
  | .sorted => [[.slice ty,.boolean]]
  | .check _ => [[.slice ty,.slice ty,.boolean]]
  | .strip _ => [[.slice ty,.slice ty,.slice ty]]

def Implementation (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Match → Type
  | .equal => PLift (Body q WordEquality.code 1)
  | .same => Equal.Worker rs p q ty
  | .contains => Contains.Worker rs p q ty
  | .find => Contains.Search rs p q ty
  | .sorted => OrderTest.Worker rs p q ty
  | .check side => Ends.Test side rs p q ty
  | .strip side => Ends.Remove side rs p q ty

def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) :
    (op : Match) → Option (Implementation rs p q ty op)
  | .equal => body? q WordEquality.code 1
  | .same => Equal.inspect rs p q ty
  | .contains => Contains.inspect rs p q ty
  | .find => Contains.search? rs p q ty
  | .sorted => OrderTest.inspect rs p q ty
  | .check side => Ends.test? side rs p q ty
  | .strip side => Ends.remove? side rs p q ty

end Match

end ViveProofs.Libraries.Slices
