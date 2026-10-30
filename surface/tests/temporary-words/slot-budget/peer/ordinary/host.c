#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_outcome(uint64_t, uint64_t, uint64_t *, uint64_t *);
int main(int argc, char **argv) {
  if (argc < 2) return 2;
  for (int a = 1; a < argc; ++a) {
    uint64_t inputs[2] = {0}, outputs[2];
    for (int i = 0; i < 2; ++i) outputs[i] = UINT64_C(987654321) + i;
    char *next = argv[a], *end;
    for (int i = 0; i < 2; ++i) {
      inputs[i] = strtoull(next, &end, 10);
      if (end == next || (i + 1 < 2 ? *end != ',' : *end != 0)) return 3;
      next = end + 1;
    }
    bool ok = vive_outcome(inputs[0], inputs[1], &outputs[0], &outputs[1]);
    if (!ok) for (int i = 0; i < 2; ++i)
      if (outputs[i] != UINT64_C(987654321) + i) return 4;
    printf("{\"inputs\":[");
    for (int i = 0; i < 2; ++i) printf("%s%" PRIu64, i ? "," : "", inputs[i]);
    printf("],\"ok\":%s,\"words\":[", ok ? "true" : "false");
    if (ok) for (int i = 0; i < 2; ++i) printf("%s%" PRIu64, i ? "," : "", outputs[i]);
    puts("],\"fault\":null}");
  }
  return 0;
}
