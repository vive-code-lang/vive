// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// E2 same-unit controls: the callee body is visible to the optimizer.
inline int i_cref(const int& a, const int& b) { return a + b; }
static __attribute__((noinline)) int s_cref(const int& a, const int& b) { return a + b; }   // internal linkage
__attribute__((noinline)) int e_cref(const int& a, const int& b) { return a + b; }          // external linkage
int probe_same_inline(int x, int y) { return i_cref(x, y); }
int probe_same_static_noinline(int x, int y) { return s_cref(x, y); }
int probe_same_extern_noinline(int x, int y) { return e_cref(x, y); }
