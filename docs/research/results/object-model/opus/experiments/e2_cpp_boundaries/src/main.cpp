// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// E2 caller unit: opaque separate-unit, indirect, foreign-style and dynamic boundaries.
#include <cstdio>
int add_cref(const int& a, const int& b);
int add_val(int a, int b);
extern "C" int add_c(const int* a, const int* b);
int lib_probe(int x, int y);
int probe_same_inline(int, int); int probe_same_static_noinline(int, int); int probe_same_extern_noinline(int, int);
int probe_sep_cref(int x, int y) { return add_cref(x, y); }
int probe_sep_val(int x, int y) { return add_val(x, y); }
int probe_sep_c(int x, int y) { return add_c(&x, &y); }
int (*volatile indirect_fp)(const int&, const int&) = add_cref;
int probe_indirect(int x, int y) { return indirect_fp(x, y); }
int main() {
  volatile int vx = 40, vy = 2; int x = vx, y = vy;
  std::printf("inline=%d static=%d extern=%d sep_cref=%d sep_val=%d sep_c=%d indirect=%d lib=%d\n",
    probe_same_inline(x, y), probe_same_static_noinline(x, y), probe_same_extern_noinline(x, y),
    probe_sep_cref(x, y), probe_sep_val(x, y), probe_sep_c(x, y), probe_indirect(x, y), lib_probe(x, y));
}
