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
  let node := base + 3
  let parents := base + 4
  let best := base + 5
  let right := base + 6
  let chosen := base + 7
  let rightAt := base + 8
  let siblings := base + 9
  let parentAt := base + 10
  let order := base + 11
  [.step (.set node (.reg start)) 1 1,
   .step (.bin .shr parents (.reg stop) (.lit 1)) 2 2,
   .step (.cmp .lt (.reg node) (.reg parents)) 3 22,
   .step (.bin .shl best (.reg node) (.lit 1)) 4 4,
   .step (.bin .add best (.reg best) (.lit 1)) 5 5,
   .step (.bin .add right (.reg best) (.lit 1)) 6 6,
   .step (.bin .add chosen (.reg base) (.reg best)) 7 7,
   .step (.cmp .lt (.reg right) (.reg stop)) 8 14,
   .step (.bin .add rightAt (.reg base) (.reg right)) 9 9,
   .step (.clear siblings) 10 10,
   .step (.call cmp [] (args ++ [chosen, rightAt, siblings]) []) 11 23,
   .step (.cmp .eq (.reg siblings) (.lit 0)) 12 14,
   .step (.set best (.reg right)) 13 13,
   .step (.set chosen (.reg rightAt)) 14 14,
   .step (.bin .add parentAt (.reg base) (.reg node)) 15 15,
   .step (.clear order) 16 16,
   .step (.call cmp [] (args ++ [parentAt, chosen, order]) []) 17 23,
   .step (.cmp .eq (.reg order) (.lit 0)) 19 18,
   .jump 22,
   .step (.call exchange [] (storage ++ [parentAt, chosen]) []) 20 23,
   .step (.set node (.reg best)) 21 21,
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
   .step (.call leaf [] [width] []) 6 8,
   .step (.call insertion [] (args ++ [lo, hi, zeroSlot, complete]) []) 7 27,
   .ret true,
   .step (.cmp .eq (.reg depth) (.lit 0)) 9 10,
   .jump 25,
   .step (.bin .sub depth (.reg depth) (.lit 1)) 11 11,
   .step (.call partition [] (args ++ [lo, hi, low, high]) []) 12 27,
   .step (.bin .sub left (.reg low) (.reg lo)) 13 13,
   .step (.bin .sub right (.reg hi) (.reg high)) 14 14,
   .step (.cmp .lt (.reg left) (.reg right)) 15 19,
   .step (.cmp .lt (.lit 1) (.reg left)) 16 17,
   .step (.call quick [] (args ++ [lo, low, depth]) []) 17 27,
   .step (.set lo (.reg high)) 18 18,
   .jump 22,
   .step (.cmp .lt (.lit 1) (.reg right)) 20 21,
   .step (.call quick [] (args ++ [high, hi, depth]) []) 21 27,
   .step (.set hi (.reg low)) 22 22,
   .step (.drop low) 23 23,
   .step (.drop high) 24 24,
   .jump 4,
   .step (.call heap [] (args ++ [lo, hi]) []) 26 27,
   .ret true,
   .ret false]

/-- Three positions follow the receiver inputs in both sorts. -/
def medianBody (args : List Nat) (cmp : String) : List Instr :=
  let first := args.length
  let middle := first+1
  let last := first+2
  let result := first+3
  let rank := first+4
  let low := first+5
  let high := first+6
  let compareAt (x y : Nat) := Op.call cmp [] (args ++ [x,y,rank]) []
  [.step (compareAt first middle) 1 16,
   .step (.cmp .eq (.reg rank) (.lit 2)) 5 2,
   .step (.set low (.reg first)) 3 3,
   .step (.set high (.reg middle)) 4 4,
   .jump 7,
   .step (.set low (.reg middle)) 6 6,
   .step (.set high (.reg first)) 7 7,
   .step (.drop rank) 8 8,
   .step (compareAt high last) 9 16,
   .step (.cmp .eq (.reg rank) (.lit 2)) 12 10,
   .step (.set result (.reg high)) 11 11,
   .ret true,
   .step (.drop rank) 13 13,
   .step (compareAt low last) 14 16,
   .step (.select .eq result (.reg rank) (.lit 2) (.reg low) (.reg last)) 15 15,
   .ret true,
   .ret false]

/-- The view chooses its pivot before the partition fragment. A resident slice
    receives the pivot as an input. Both use the same six scan registers. -/
def partitionTail (args storage : List Nat) (pivot low pc : Nat) (exchange cmp : String) : List Instr :=
  let base := args.length
  let stop := base + 1
  let high := low + 1
  let last := base + 5
  let left := 10
  let i := 11
  let equal := 12
  let first := 13
  let delta := 14
  let order := 15
  let step (op : Op) (yes no : Nat) : Instr := .step op (pc+yes) (pc+no)
  [step (.bin .sub last (.reg stop) (.lit 1)) 1 1,
   step (.call exchange [] (storage ++ [pivot, last]) []) 2 33,
   step (.set left (.reg base)) 3 3,
   step (.set i (.reg base)) 4 4,
   step (.cmp .lt (.reg i) (.reg last)) 5 14,
   step (.clear first) 6 6,
   step (.call cmp [] (args ++ [i, last, first]) []) 7 33,
   step (.call exchange [] (storage ++ [left, i]) []) 8 33,
   step (.cmp .eq (.reg first) (.lit 1)) 9 10,
   .jump (pc+14),
   step (.select .eq delta (.reg first) (.lit 0) (.lit 1) (.lit 0)) 11 11,
   step (.bin .add left (.reg left) (.reg delta)) 12 12,
   step (.bin .add i (.reg i) (.lit 1)) 13 13,
   .jump (pc+4),
   step (.set equal (.reg left)) 15 15,
   step (.cmp .lt (.reg i) (.reg last)) 16 18,
   step (.bin .add equal (.reg left) (.lit 1)) 17 17,
   step (.bin .add i (.reg i) (.lit 1)) 18 18,
   step (.cmp .lt (.reg i) (.reg last)) 19 29,
   step (.clear order) 20 20,
   step (.call cmp [] (args ++ [i, last, order]) []) 21 33,
   step (.cmp .eq (.reg order) (.lit 2)) 27 22,
   step (.call exchange [] (storage ++ [equal, i]) []) 23 33,
   step (.cmp .eq (.reg order) (.lit 1)) 26 24,
   step (.call exchange [] (storage ++ [left, equal]) []) 25 33,
   step (.bin .add left (.reg left) (.lit 1)) 26 26,
   step (.bin .add equal (.reg equal) (.lit 1)) 27 27,
   step (.bin .add i (.reg i) (.lit 1)) 28 28,
   .jump (pc+18),
   step (.call exchange [] (storage ++ [equal, last]) []) 30 33,
   step (.set low (.reg left)) 31 31,
   step (.bin .add high (.reg equal) (.lit 1)) 32 32,
   .ret true,
   .ret false]

end ViveProofs.Libraries.IndexedSort
