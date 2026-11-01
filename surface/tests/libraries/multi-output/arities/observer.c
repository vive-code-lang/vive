/* Runtime inputs only; no expected values or compiler-generated oracle. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <errno.h>
#include <string.h>
#include <ctype.h>

#if OUTPUTS == 1
#define POINTERS uint64_t *
#define RESULTS &out[0]
#elif OUTPUTS == 2
#define POINTERS uint64_t *, uint64_t *
#define RESULTS &out[0], &out[1]
#elif OUTPUTS == 3
#define POINTERS uint64_t *, uint64_t *, uint64_t *
#define RESULTS &out[0], &out[1], &out[2]
#elif OUTPUTS == 4
#define POINTERS uint64_t *, uint64_t *, uint64_t *, uint64_t *
#define RESULTS &out[0], &out[1], &out[2], &out[3]
#else
#error Expected one tag/scalar and at most three payload words
#endif
extern bool vive_arity(uint64_t, uint64_t, uint64_t, POINTERS);

static int observe(const uint64_t input[3]) {
    uint64_t out[OUTPUTS];
    for (unsigned i = 0; i < OUTPUTS; ++i) out[i] = UINT64_MAX - i;
    bool ok = vive_arity(input[0], input[1], input[2], RESULTS);
    if (!ok) for (unsigned i = 0; i < OUTPUTS; ++i)
        if (out[i] != UINT64_MAX - i) return 4;
    printf("{\"inputs\":[%" PRIu64 ",%" PRIu64 ",%" PRIu64 "],\"ok\":%s,\"words\":[",
        input[0], input[1], input[2], ok ? "true" : "false");
    if (ok) for (unsigned i = 0; i < OUTPUTS; ++i) printf("%s%" PRIu64, i ? "," : "", out[i]);
    puts("],\"fault\":null}");
    return 0;
}

static int parse_word(const char *text, char **end, uint64_t *out) {
    while (isspace((unsigned char)*text)) ++text;
    if (!*text || *text == '-') return 3;
    errno = 0;
    unsigned long long value = strtoull(text, end, 10);
    if (*end == text || errno == ERANGE || value > UINT64_MAX) return 3;
    *out = value;
    return 0;
}

int main(int argc, char **argv) {
    uint64_t input[3];
    if (argc == 2 && strcmp(argv[1], "--batch") == 0) {
        char line[256];
        while (fgets(line, sizeof line, stdin)) {
            if (!strchr(line, '\n')) return 3;
            char *cursor = line;
            for (unsigned i = 0; i < 3; ++i) {
                if (i && !isspace((unsigned char)*cursor)) return 3;
                if (parse_word(cursor, &cursor, &input[i])) return 3;
            }
            while (isspace((unsigned char)*cursor)) ++cursor;
            if (*cursor) return 3;
            int code = observe(input);
            if (code) return code;
        }
        return ferror(stdin) ? 5 : 0;
    }
    if (argc != 4) return 2;
    for (unsigned i = 0; i < 3; ++i) {
        char *end;
        if (parse_word(argv[i+1], &end, &input[i]) || *end) return 3;
    }
    return observe(input);
}
