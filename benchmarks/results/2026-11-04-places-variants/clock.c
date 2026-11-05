#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef uint64_t Word;
typedef bool (*Tree)(Word, Word, Word, Word, Word *);
typedef bool (*Map)(Word, Word, Word *);
typedef bool (*Header)(const uint8_t *, size_t, Word, Word *, Word *, Word *, Word *,
                       Word *, Word *, Word *, Word *, Word *, Word *, Word *, Word *, Word *);
typedef bool (*Rows)(uint8_t *, size_t, Word, Word, Word, Word, Word, Word, Word *);

#define DECLARE(arm) \
  extern bool vive_##arm##_btree(Word, Word, Word, Word, Word *); \
  extern bool vive_##arm##_hash(Word, Word, Word, Word, Word *); \
  extern bool vive_##arm##_map(Word, Word, Word *); \
  extern bool vive_##arm##_rows(uint8_t *, size_t, Word, Word, Word, Word, Word, Word, Word *); \
  extern bool vive_##arm##_bmp(const uint8_t *, size_t, Word, Word *, Word *, Word *, Word *, \
                               Word *, Word *, Word *, Word *, Word *, Word *, Word *, Word *, Word *)
DECLARE(before);
DECLARE(compiler);
DECLARE(after);

#define ARMS(name) {vive_before_##name, vive_compiler_##name, vive_after_##name}
static const Tree trees[] = ARMS(btree), hashes[] = ARMS(hash);
static const Map maps[] = ARMS(map);
static const Header headers[] = ARMS(bmp);
static const Rows row_swaps[] = ARMS(rows);

static Word ticks(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (Word)t.tv_sec * 1000000000 + t.tv_nsec;
}

static Word run(int workload, int arm, int seed, int calls) {
  uint8_t bmp[96] = {[0]='B', [1]='M', [2]=96, [10]=70, [14]=56, [22]=1, [26]=1,
                     [28]=32, [30]=3, [54]=255, [59]=255, [64]=255, [69]=255};
  uint8_t rows[96];
  for (size_t i = 0; i < sizeof rows; ++i) rows[i] = (uint8_t)(i + seed);
  Word checksum = 0;
  for (int i = 0; i < calls; ++i) {
    Word n = (unsigned)(i + seed), value = 0;
    bool ok;
    switch (workload) {
      case 0: ok = trees[arm](15 + (n & 3), n & 15, 3, n & 3, &value); break;
      case 1: ok = hashes[arm](24 + (n & 7), n & 7, 4, n & 1, &value); break;
      case 2: ok = maps[arm](n & 31, n & 1, &value); break;
      case 3: {
        Word o[13];
        bmp[18] = (uint8_t)(1 + (n & 63));
        ok = headers[arm](bmp, sizeof bmp, sizeof bmp, o, o+1, o+2, o+3, o+4, o+5, o+6,
                          o+7, o+8, o+9, o+10, o+11, o+12);
        value = o[4] + o[8] + o[11] + o[12];
        break;
      }
      default:
        ok = row_swaps[arm](rows, sizeof rows, 3, 8, 8, n & 7, (n >> 3) & 7, n & 3, &value);
    }
    if (!ok) abort();
    checksum += value;
  }
  return checksum;
}

#ifdef COUNT_ALLOCATIONS
static unsigned long long allocations;
void *count_malloc(size_t n) { ++allocations; return malloc(n); }
void *count_calloc(size_t n, size_t s) { ++allocations; return calloc(n, s); }
void *count_realloc(void *p, size_t n) { ++allocations; return realloc(p, n); }
#endif

int main(void) {
  const char *names[] = {"btree", "hash", "map", "bmp", "rows"};
#ifdef COUNT_ALLOCATIONS
  puts("case,calls,before_allocations,compiler_allocations,after_allocations");
  for (int id = 0; id < 5; ++id) {
    printf("%s,64", names[id]);
    for (int arm = 0; arm < 3; ++arm) {
      allocations = 0;
      run(id, arm, 0, 64);
      printf(",%llu", allocations);
    }
    putchar('\n');
  }
#else
  const int calls[] = {8000, 4000, 160000, 1000000, 260000};
  const int orders[][3] = {{0,1,2}, {1,2,0}, {2,0,1}, {2,1,0}, {1,0,2}, {0,2,1}};
  for (int case_id = 0; case_id < 5; ++case_id) {
    for (int arm = 0; arm < 3; ++arm) run(case_id, arm, 0, calls[case_id]);
    for (int sample = 0; sample < 30; ++sample) {
      Word ns[3], sum[3];
      for (int turn = 0; turn < 3; ++turn) {
        int arm = orders[sample % 6][turn];
        Word start = ticks();
        sum[arm] = run(case_id, arm, 17 * sample, calls[case_id]);
        ns[arm] = ticks() - start;
      }
      if (sum[0] != sum[1] || sum[0] != sum[2]) return 1;
      printf("%s,%d,%d,%llu,%llu,%llu,%llu\n", names[case_id], sample, calls[case_id],
             (unsigned long long)ns[0], (unsigned long long)ns[1],
             (unsigned long long)ns[2], (unsigned long long)sum[0]);
    }
  }
#endif
}
