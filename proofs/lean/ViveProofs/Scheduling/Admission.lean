-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Enumeration.Tree
import ViveProofs.Scheduling.Admission.Dynamic.History.Grants
import ViveProofs.Scheduling.Admission.Dynamic.History.Reader
import ViveProofs.Scheduling.Admission.Dynamic.Infinite
import ViveProofs.Scheduling.Admission.Dynamic.Ordinary
import ViveProofs.Scheduling.Admission.Order.Chain
import ViveProofs.Scheduling.Admission.Order.Read
import ViveProofs.Scheduling.Admission.Visit

/-! # Scheduler admission

A replay mask can deny a launch at a selected worker or dispatch
site. The dynamic semantics can instead follow a sequence of host
choices, retaining the offers and granted launches in their order. -/
