#include <stdint.h>
#include <stdio.h>
int main(void) {
  uint64_t xs[18], result = 456, wanted = 0;
  for (int i = 0; i < 18; ++i) {
    xs[i] = 123456789012347ULL * (1 + i);
    wanted += xs[i];
  }
  if (vive_apply((uint8_t*)xs, sizeof xs - 1, &result) || result != 456 || !xs[0]) return 1;
  int ran = vive_apply((uint8_t*)xs, sizeof xs, &result);
#if !defined(VIVE_DISABLE_ASM) && (defined(__x86_64__) || defined(__aarch64__))
  if (!ran || result != wanted) return 2;
  for (int i = 0; i < 18; ++i) if (xs[i]) return 3;
#else
  if (ran || result != 456 || !xs[0]) return 4;
#endif
  puts("1");
}
