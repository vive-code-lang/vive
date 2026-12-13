-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core

/-- The caller prepends either a view or a shared slice and its ordering policy.
    All remaining slots belong to the same indexed scan. -/
def directionBody (args : List Nat) (shared : String) : List Instr :=
  let count := args.length
  let way := count + 1
  let i := count + 2
  let prior := count + 3
  let order := count + 4
  [.step (.set i (.lit 1)) 1 1,
   .step (.cmp .lt (.reg i) (.reg count)) 2 21,
   .step (.bin .sub prior (.reg i) (.lit 1)) 3 3,
   .step (.call shared [] (args ++ [prior, i, order]) []) 4 27,
   .step (.bin .add i (.reg i) (.lit 1)) 5 5,
   .step (.cmp .eq (.reg order) (.lit 1)) 6 8,
   .step (.drop order) 7 7,
   .jump 1,
   .step (.cmp .eq (.reg order) (.lit 0)) 9 15,
   .step (.drop order) 10 10,
   .step (.cmp .lt (.reg i) (.reg count)) 11 21,
   .step (.bin .sub prior (.reg i) (.lit 1)) 12 12,
   .step (.call shared [] (args ++ [prior, i, order]) []) 13 27,
   .step (.bin .add i (.reg i) (.lit 1)) 14 14,
   .step (.cmp .eq (.reg order) (.lit 2)) 25 9,
   .step (.drop order) 16 16,
   .step (.cmp .lt (.reg i) (.reg count)) 17 23,
   .step (.bin .sub prior (.reg i) (.lit 1)) 18 18,
   .step (.call shared [] (args ++ [prior, i, order]) []) 19 27,
   .step (.bin .add i (.reg i) (.lit 1)) 20 20,
   .step (.cmp .eq (.reg order) (.lit 0)) 25 15,
   .step (.set way (.lit 0)) 22 22,
   .ret true,
   .step (.set way (.lit 1)) 24 24,
   .ret true,
   .step (.set way (.lit 2)) 26 26,
   .ret true,
   .ret false]

def siftBody (args storage : List Nat) (cmp exchange : String) : List Instr :=
  let base := args.length
  let start := base + 1
  let stop := base + 2
  let order := base + 3
  let node := base + 4
  let parents := base + 5
  let left := base + 6
  let right := base + 7
  let leftAt := base + 8
  let rightAt := base + 9
  let parentAt := base + 10
  [.step (.set node (.reg start)) 1 1,
   .step (.bin .shr parents (.reg stop) (.lit 1)) 2 2,
   .step (.cmp .lt (.reg node) (.reg parents)) 3 21,
   .step (.bin .shl left (.reg node) (.lit 1)) 4 4,
   .step (.bin .add left (.reg left) (.lit 1)) 5 5,
   .step (.bin .add right (.reg left) (.lit 1)) 6 6,
   .step (.cmp .lt (.reg right) (.reg stop)) 7 13,
   .step (.bin .add leftAt (.reg base) (.reg left)) 8 8,
   .step (.bin .add rightAt (.reg base) (.reg right)) 9 9,
   .step (.call cmp [] (args ++ [leftAt, rightAt, order]) []) 10 22,
   .step (.cmp .eq (.reg order) (.lit 0)) 11 12,
   .step (.set left (.reg right)) 12 12,
   .step (.drop order) 13 13,
   .step (.bin .add parentAt (.reg base) (.reg node)) 14 14,
   .step (.bin .add leftAt (.reg base) (.reg left)) 15 15,
   .step (.call cmp [] (args ++ [parentAt, leftAt, order]) []) 16 22,
   .step (.cmp .eq (.reg order) (.lit 0)) 17 21,
   .step (.drop order) 18 18,
   .step (.call exchange [] (storage ++ [parentAt, leftAt]) []) 19 22,
   .step (.set node (.reg left)) 20 20,
   .jump 2,
   .ret true,
   .ret false]

/-- Comparisons carry the policy, while exchanges need only the selected storage. -/
def heapBody (args storage : List Nat) (sift exchange : String) : List Instr :=
  let base := args.length
  let stop := base + 1
  let count := base + 2
  let pivot := base + 3
  let zeroSlot := base + 4
  let remaining := base + 5
  let last := base + 6
  [.step (.bin .sub count (.reg stop) (.reg base)) 1 1,
   .step (.bin .shr pivot (.reg count) (.lit 1)) 2 2,
   .step (.set zeroSlot (.lit 0)) 3 3,
   .step (.cmp .eq (.reg pivot) (.lit 0)) 7 4,
   .step (.bin .sub pivot (.reg pivot) (.lit 1)) 5 5,
   .step (.call sift [] (args ++ [base, pivot, count]) []) 6 15,
   .jump 3,
   .step (.set remaining (.reg count)) 8 8,
   .step (.cmp .lt (.lit 1) (.reg remaining)) 9 14,
   .step (.bin .sub remaining (.reg remaining) (.lit 1)) 10 10,
   .step (.bin .add last (.reg base) (.reg remaining)) 11 11,
   .step (.call exchange [] (storage ++ [base, last]) []) 12 15,
   .step (.call sift [] (args ++ [base, zeroSlot, remaining]) []) 13 15,
   .jump 8,
   .ret true,
   .ret false]

def quickBody (args : List Nat) (leaf partition quick insertion heap : String) : List Instr :=
  let base := args.length
  let stop := base + 1
  let limit := base + 2
  let low := base + 3
  let high := base + 4
  let complete := base + 5
  let lo := base + 6
  let hi := base + 7
  let depth := base + 8
  let width := base + 9
  let left := base + 10
  let right := base + 11
  let zeroSlot := base + 12
  [.step (.set zeroSlot (.lit 0)) 1 1,
   .step (.set lo (.reg base)) 2 2,
   .step (.set hi (.reg stop)) 3 3,
   .step (.set depth (.reg limit)) 4 4,
   .step (.bin .sub width (.reg hi) (.reg lo)) 5 5,
   .step (.call leaf [] [width] []) 22 6,
   .step (.cmp .eq (.reg depth) (.lit 0)) 24 7,
   .step (.bin .sub depth (.reg depth) (.lit 1)) 8 8,
   .step (.call partition [] (args ++ [lo, hi, low, high]) []) 9 26,
   .step (.bin .sub left (.reg low) (.reg lo)) 10 10,
   .step (.bin .sub right (.reg hi) (.reg high)) 11 11,
   .step (.cmp .lt (.reg left) (.reg right)) 12 16,
   .step (.cmp .lt (.lit 1) (.reg left)) 13 14,
   .step (.call quick [] (args ++ [lo, low, depth]) []) 14 26,
   .step (.set lo (.reg high)) 15 15,
   .jump 19,
   .step (.cmp .lt (.lit 1) (.reg right)) 17 18,
   .step (.call quick [] (args ++ [high, hi, depth]) []) 18 26,
   .step (.set hi (.reg low)) 19 19,
   .step (.drop low) 20 20,
   .step (.drop high) 21 21,
   .jump 4,
   .step (.call insertion [] (args ++ [lo, hi, zeroSlot, complete]) []) 23 26,
   .ret true,
   .step (.call heap [] (args ++ [lo, hi]) []) 25 26,
   .ret true,
   .ret false]

/-- Both forms of indexed insertion keep the range, budget and locals
    after the comparison operands. Interchange may need fewer operands. -/
def insertionBody (cmpPrefix swapPrefix : List Nat) (cmp credit exchange : String) : List Instr :=
  let base := cmpPrefix.length
  let stop := base + 1
  let probing := base + 2
  let complete := base + 3
  let i := base + 4
  let moved := base + 5
  let j := base + 6
  let before := base + 7
  let order := base + 8
  let progress := base + 9
  let available := base + 10
  [.step (.set (base + 11) (.reg base)) 1 1,
   .step (.set (base + 12) (.reg stop)) 2 2,
   .step (.set (base + 13) (.reg probing)) 3 3,
   .step (.set i (.reg base)) 4 4,
   .step (.set moved (.lit 0)) 5 5,
   .step (.bin .add i (.reg i) (.lit 1)) 6 6,
   .step (.cmp .lt (.reg i) (.reg stop)) 7 24,
   .step (.set j (.reg i)) 8 8,
   .step (.cmp .lt (.reg base) (.reg j)) 9 5,
   .step (.bin .sub before (.reg j) (.lit 1)) 10 10,
   .step (.call cmp [] (cmpPrefix ++ [j,before,order]) []) 11 28,
   .step (.cmp .eq (.reg order) (.lit 0)) 12 22,
   .step (.drop order) 13 13,
   .step (.cmp .eq (.reg probing) (.lit 0)) 19 14,
   .step (.bin .sub progress (.reg i) (.reg base)) 15 15,
   .step (.clear available) 16 16,
   .step (.call credit [] [progress,available] []) 17 28,
   .step (.cmp .lt (.reg moved) (.reg available)) 18 26,
   .step (.bin .add moved (.reg moved) (.lit 1)) 19 19,
   .step (.call exchange [] (swapPrefix ++ [j,before]) []) 20 28,
   .step (.set j (.reg before)) 21 21,
   .jump 8,
   .step (.drop order) 23 23,
   .jump 5,
   .step (.set complete (.lit 1)) 25 25,
   .ret true,
   .step (.set complete (.lit 0)) 27 27,
   .ret true,
   .ret false]

/-- Select the middle of three positions. The view starts after copying
    its public value parameters. The resident worker reads them in place. -/
def pivotTail (args : List Nat) (first pc : Nat) (cmp : String) : List Instr :=
  let middle := first+1
  let last := first+2
  let result := args.length+3
  let rank := args.length+4
  let low := args.length+5
  let high := args.length+6
  let step (op : Op) (yes no : Nat) : Instr := .step op (pc+yes) (pc+no)
  let compareAt (x y : Nat) := Op.call cmp [] (args ++ [x,y,rank]) []
  [step (compareAt first middle) 1 16,
   step (.cmp .eq (.reg rank) (.lit 2)) 5 2,
   step (.set low (.reg first)) 3 3,
   step (.set high (.reg middle)) 4 4,
   .jump (pc+7),
   step (.set low (.reg middle)) 6 6,
   step (.set high (.reg first)) 7 7,
   step (.drop rank) 8 8,
   step (compareAt high last) 9 16,
   step (.cmp .eq (.reg rank) (.lit 2)) 12 10,
   step (.set result (.reg high)) 11 11,
   .ret true,
   step (.drop rank) 13 13,
   step (compareAt low last) 14 16,
   step (.select .eq result (.reg rank) (.lit 2) (.reg low) (.reg last)) 15 15,
   .ret true,
   .ret false]

/-- The view chooses its pivot before the partition fragment. A resident slice
    receives the pivot as an input. The five scan registers coincide. -/
def partitionTail (args storage : List Nat) (pivot low pc : Nat) (exchange cmp : String) : List Instr :=
  let base := args.length
  let stop := base + 1
  let high := low + 1
  let last := base + 5
  let left := 10
  let i := 11
  let order := 12
  let delta := 13
  let equal := 14
  let step (op : Op) (yes no : Nat) : Instr := .step op (pc+yes) (pc+no)
  [step (.bin .sub last (.reg stop) (.lit 1)) 1 1,
   step (.call exchange [] (storage ++ [pivot, last]) []) 2 33,
   step (.set left (.reg base)) 3 3,
   step (.set i (.reg base)) 4 4,
   step (.cmp .lt (.reg i) (.reg last)) 5 28,
   step (.call cmp [] (args ++ [i, last, order]) []) 6 33,
   step (.cmp .eq (.reg order) (.lit 1)) 13 7,
   step (.call exchange [] (storage ++ [left, i]) []) 8 33,
   step (.select .eq delta (.reg order) (.lit 0) (.lit 1) (.lit 0)) 9 9,
   step (.drop order) 10 10,
   step (.bin .add left (.reg left) (.reg delta)) 11 11,
   step (.bin .add i (.reg i) (.lit 1)) 12 12,
   .jump (pc+4),
   step (.drop order) 14 14,
   step (.call exchange [] (storage ++ [left, i]) []) 15 33,
   step (.bin .add equal (.reg left) (.lit 1)) 16 16,
   step (.bin .add i (.reg i) (.lit 1)) 17 17,
   step (.cmp .lt (.reg i) (.reg last)) 18 29,
   step (.call cmp [] (args ++ [i, last, order]) []) 19 33,
   step (.cmp .eq (.reg order) (.lit 2)) 25 20,
   step (.call exchange [] (storage ++ [equal, i]) []) 21 33,
   step (.cmp .eq (.reg order) (.lit 1)) 24 22,
   step (.call exchange [] (storage ++ [left, equal]) []) 23 33,
   step (.bin .add left (.reg left) (.lit 1)) 24 24,
   step (.bin .add equal (.reg equal) (.lit 1)) 25 25,
   step (.drop order) 26 26,
   step (.bin .add i (.reg i) (.lit 1)) 27 27,
   .jump (pc+17),
   step (.set equal (.reg left)) 29 29,
   step (.call exchange [] (storage ++ [equal, last]) []) 30 33,
   step (.set low (.reg left)) 31 31,
   step (.bin .add high (.reg equal) (.lit 1)) 32 32,
   .ret true,
   .ret false]

end ViveProofs.Libraries.IndexedSort
