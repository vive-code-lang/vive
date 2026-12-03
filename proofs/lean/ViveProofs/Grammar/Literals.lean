-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Literals.Floating
import ViveProofs.Grammar.Literals.Strings
import ViveProofs.Grammar.Literals.Symbols

/-! S-LEX-001 and S-FRAME-001 define classes over complete token
spellings. The grammar admits decimal floats and escaped Unicode strings.
The value lexer currently splits decimal points from adjoining digits, and
the mixed lexer retains quoted spellings for a later reader. Membership
here is a fact about syntax, independent of those profiles' admission. -/
