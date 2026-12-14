/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Lean runs these at startup. Keep them on neighboring pages. */
SECTIONS {
    .text.init : { *(.text.initialize_*) *(.text._init_l_*) }
} INSERT BEFORE .text;
