// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// E6 package p, version B: Add now also retains its first argument (body-only edit, same signature).
package p

var sink *int

//go:noinline
func Add(a, b *int) int { sink = a; return *a + *b } // body edit: now escapes a

//go:noinline
func Keep(a *int) { sink = a } // stores the pointer: escapes

//go:noinline
func Same(a, b *int) bool { return a == b } // identity comparison only
