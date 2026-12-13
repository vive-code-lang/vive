-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Reader
import ViveProofs.Expressions.Progress.Reference

/-! # Word expressions

`WordProcedure.certifyFile` interprets the defining logical body and
compares it with the selected worker. `WordProcedure.exec` gives the
authored result or refusal, unchanged memory and a sufficient instruction
budget for every ordered tuple of word arguments. -/
