#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_pair(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool __real_vsql_open(uint64_t, uint64_t *);
bool __real_vsql_prepare(uint64_t, uint64_t, uint64_t *);
static uint64_t latest;
static unsigned lookups, preparations, substitutions;
static bool substitute_prepare;

bool __wrap_vsql_open(uint64_t tag, uint64_t *db) {
    if (!__real_vsql_open(tag, db)) return false;
    latest = *db;
    return true;
}

/* Deliberately return another live SQLite database at the nested prepare only. */
bool __wrap_vsql_parent(uint64_t stmt, uint64_t *db) {
    (void)stmt;
    ++lookups;
    *db = latest;
    return true;
}

bool __wrap_vsql_prepare(uint64_t db, uint64_t mode, uint64_t *stmt) {
    if (++preparations == 3) {
        assert(db != latest);
        if (substitute_prepare) { ++substitutions; db = latest; }
    }
    return __real_vsql_prepare(db, mode, stmt);
}

void observed(const char *action, uint64_t db, uint64_t stmt, int rc) {
    (void)db; (void)stmt;
    printf("%s %d\n", action, rc);
}

int main(int argc, char **argv) {
    uint64_t a, b, nested;
    assert(argc == 2);
    substitute_prepare = strcmp(argv[1], "prepare") == 0;
    assert(vive_pair(11, 47, 0, &a, &b, &nested));
    assert(lookups == 0 && preparations == 3 && substitutions == (unsigned)substitute_prepare);
    assert(a == 11 && b == 47 && nested == (substitute_prepare ? 47 : 11));
    printf("parent-lookups %u substituted-prepares %u nested %lu\n", lookups, substitutions, (unsigned long)nested);
    return 0;
}
