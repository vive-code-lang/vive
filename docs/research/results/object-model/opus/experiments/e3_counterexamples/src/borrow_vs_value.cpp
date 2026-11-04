// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// E3: each case contrasts a const-reference parameter with a by-value parameter.
// If the two differ, a compiler may not silently swap one physical convention for the other.
#include <cstdint>
#include <cstdio>
#define NI __attribute__((noinline))
// C1 identity observation without escape
NI bool same_ref(const int& a, const int& b) { return &a == &b; }
NI bool same_val(int a, int b) { return &a == &b; }
// C2 alias with mutation through another parameter
NI int write_then_read_ref(const int& a, int& out) { out = 7; return a; }
NI int write_then_read_val(int a, int& out) { out = 7; return a; }
// C3 interior mutation through a const reference (`mutable`)
struct Counter { mutable int hits = 0; int get() const { ++hits; return 5; } };
NI int observe_ref(const Counter& c) { c.get(); c.get(); return c.hits; }
NI int observe_val(Counter c) { c.get(); c.get(); return c.hits; }
// C4 callback re-entrancy: the referent changes during the call through a different path
int g_value = 1;
void bump() { g_value = 2; }
NI int read_around_ref(const int& a, void (*cb)()) { int before = a; cb(); return before * 10 + a; }
NI int read_around_val(int a, void (*cb)()) { int before = a; cb(); return before * 10 + a; }
// C5 result-slot / output aliasing
struct Big { long w[8]; };
NI Big rotate(const Big& a) { Big r; for (int i = 0; i < 8; i++) r.w[i] = a.w[(i + 1) % 8]; return r; }
NI void rotate_into(Big* out, const Big* a) { for (int i = 0; i < 8; i++) out->w[i] = a->w[(i + 1) % 8]; }
// C6 address-derived value observed (not stored): low address bits of the caller object
NI uintptr_t tag_ref(const int& a) { return reinterpret_cast<uintptr_t>(&a); }
// C7 local address taken without caller identity: the callee takes the address of its OWN copy
NI int byte_sum(int a) { const unsigned char* p = reinterpret_cast<const unsigned char*>(&a); int s = 0; for (unsigned i = 0; i < sizeof a; i++) s += p[i]; return s; }
static void print_big(const char* n, const Big& b) { std::printf("%s=[", n); for (int i = 0; i < 8; i++) std::printf(i ? ",%ld" : "%ld", b.w[i]); std::printf("]\n"); }
int main() {
  int x = 1;
  std::printf("C1 same_ref(x,x)=%d same_val(x,x)=%d\n", same_ref(x, x), same_val(x, x));
  x = 1; int r1 = write_then_read_ref(x, x); int y = 1; int r2 = write_then_read_val(y, y);
  std::printf("C2 write_then_read_ref(x,x)=%d write_then_read_val(y,y)=%d\n", r1, r2);
  Counter c1, c2; int h1 = observe_ref(c1); int h2 = observe_val(c2);
  std::printf("C3 observe_ref=%d caller_hits_after_ref=%d observe_val=%d caller_hits_after_val=%d\n", h1, c1.hits, h2, c2.hits);
  g_value = 1; int a1 = read_around_ref(g_value, bump); g_value = 1; int a2 = read_around_val(g_value, bump);
  std::printf("C4 read_around_ref=%d read_around_val=%d\n", a1, a2);
  Big b = {{1, 2, 3, 4, 5, 6, 7, 8}}; b = rotate(b); print_big("C5 b=rotate(b)", b);
  Big d = {{1, 2, 3, 4, 5, 6, 7, 8}}; rotate_into(&d, &d); print_big("C5 rotate_into(&d,&d)", d);
  std::printf("C6 tag_ref(x)==&x: %d\n", tag_ref(x) == reinterpret_cast<uintptr_t>(&x));
  std::printf("C7 byte_sum(0x01020304)=%d\n", byte_sum(0x01020304));
}
