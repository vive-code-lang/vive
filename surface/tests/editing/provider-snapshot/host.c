#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern bool vive_edit(uint64_t, uint64_t *, uint64_t *);

int main(int argc, char **argv) {
  for (int i = 1; i < argc; ++i) {
    char *end;
    uint64_t input = strtoull(argv[i], &end, 10);
    if (*end) return 2;
    uint64_t tag = 111, value = 222;
    bool ok = vive_edit(input, &tag, &value);
    if (!ok && (tag != 111 || value != 222)) return 3;
    printf("{\"input\":%" PRIu64 ",\"ok\":%s,\"outputs\":[%" PRIu64 ",%" PRIu64 "]}\n",
           input, ok ? "true" : "false", tag, value);
  }
  return 0;
}
