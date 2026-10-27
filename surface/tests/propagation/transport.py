"""Dimension-only native observer, retained from the structured outcome harness.

It checks output sentinels on trap and has no language behavior expectations.
"""
def caller(arity, width):
    # Interface dimensions come from the frozen independent corpus, not emitted C.
    signature = ', '.join(['uint64_t'] * arity + ['uint64_t *'] * width)
    actuals = ', '.join([f'inputs[{i}]' for i in range(arity)] + [f'&outputs[{i}]' for i in range(width)])
    return f'''#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_outcome({signature});
int main(int argc, char **argv) {{
  if (argc < 2) return 2;
  for (int a = 1; a < argc; ++a) {{
    uint64_t inputs[{max(arity,1)}] = {{0}}, outputs[{width}];
    for (int i = 0; i < {width}; ++i) outputs[i] = UINT64_C(987654321) + i;
    char *next = argv[a], *end;
    for (int i = 0; i < {arity}; ++i) {{
      inputs[i] = strtoull(next, &end, 10);
      if (end == next || (i + 1 < {arity} ? *end != ',' : *end != 0)) return 3;
      next = end + 1;
    }}
    bool ok = vive_outcome({actuals});
    if (!ok) for (int i = 0; i < {width}; ++i)
      if (outputs[i] != UINT64_C(987654321) + i) return 4;
    printf("{{\\\"inputs\\\":[");
    for (int i = 0; i < {arity}; ++i) printf("%s%" PRIu64, i ? "," : "", inputs[i]);
    printf("],\\\"ok\\\":%s,\\\"words\\\":[", ok ? "true" : "false");
    if (ok) for (int i = 0; i < {width}; ++i) printf("%s%" PRIu64, i ? "," : "", outputs[i]);
    puts("],\\\"fault\\\":null}}");
  }}
  return 0;
}}
'''
