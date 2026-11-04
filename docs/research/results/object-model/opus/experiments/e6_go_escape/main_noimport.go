// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Same probes as main.go, without fmt, so it compiles against p's export data only (no link; see RESULTS.md).
package main

import "e6/p"

func useAdd() int   { x, y := 40, 2; return p.Add(&x, &y) }
func useKeep() int  { z := 5; p.Keep(&z); return z }
func useSame() bool { s := 1; return p.Same(&s, &s) }

func main() { println(useAdd(), useKeep(), useSame()) }
