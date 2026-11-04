// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// E2 separately compiled callee unit (also built as a shared library).
int add_cref(const int& a, const int& b) { return a + b; }          // const-ref, external linkage
int add_val(int a, int b) { return a + b; }                          // by value control
extern "C" int add_c(const int* a, const int* b) { return *a + *b; } // C ABI / foreign-style
// In-library caller: can it inline add_cref when built as a shared object (interposition)?
int lib_probe(int x, int y) { return add_cref(x, y); }
