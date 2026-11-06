// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
package main

import (
	"bufio"
	"fmt"
	"os"
	"time"
)

// Each decision takes its own snapshot. Keep the workspace across decisions.
var workspace []uint64

//go:noinline
func copiedOrder(src []uint64) int {
	if cap(workspace) < len(src) {
		workspace = make([]uint64, len(src))
	}
	words := workspace[:len(src)]
	copy(words, src)
	n := int(words[0])
	if n == 0 || uint64(n) > words[1] {
		return 0
	}
	mismatches := 0
	for i := 0; i < n; i++ {
		order, index := 2+3*i, 2+3*n+2*i
		if words[order] != 1 || words[order+1] != words[index] {
			return 0
		}
		if words[order+2] != words[index+1] {
			mismatches++
		}
	}
	if mismatches == 0 {
		return 1
	}
	if mismatches == n {
		return 2
	}
	return 0
}

func frames(n int) [4][]uint64 {
	var rows [4][]uint64
	for k := range rows {
		row := make([]uint64, 2+5*n)
		row[0], row[1] = uint64(n), uint64(n)
		for i := 0; i < n; i++ {
			order, index := 2+3*i, 2+3*n+2*i
			row[order], row[order+1], row[index] = 1, uint64(i), uint64(i)
			row[order+2], row[index+1] = uint64(i%2), uint64(i%2)
			if k == 1 {
				row[order+2] ^= 1
			}
		}
		rows[k] = row
	}
	rows[2][3], rows[3][3+3*(n-1)] = ^uint64(0), ^uint64(0)
	return rows
}

func main() {
	in := bufio.NewReader(os.Stdin)
	var n, calls int
	for {
		if _, err := fmt.Fscan(in, &n, &calls); err != nil {
			return
		}
		rows := frames(n)
		for i, expect := range [4]int{1, 2, 0, 0} {
			if copiedOrder(rows[i]) != expect {
				panic("wrong ordering decision")
			}
		}
		sum := 0
		start := time.Now()
		for i := 0; i < calls; i++ {
			sum += copiedOrder(rows[i%4])
		}
		fmt.Println(time.Since(start).Nanoseconds(), sum)
	}
}
