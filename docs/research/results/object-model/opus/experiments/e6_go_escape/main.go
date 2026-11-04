// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
package main

import (
	"e6/p"
	"fmt"
)

func useAdd() int   { x, y := 40, 2; return p.Add(&x, &y) }
func useKeep() int  { z := 5; p.Keep(&z); return z }
func useSame() bool { s := 1; return p.Same(&s, &s) }

func main() { fmt.Println(useAdd(), useKeep(), useSame()) }
