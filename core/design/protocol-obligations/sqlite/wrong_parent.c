#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

bool vive_pair(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool __real_vsql_open(uint64_t, uint64_t *);
static uint64_t latest;
static unsigned substitutions;

bool __wrap_vsql_open(uint64_t tag, uint64_t *db) {
    if (!__real_vsql_open(tag, db)) return false;
    latest = *db;
    return true;
}

/* Deliberately return another live SQLite database at the nested prepare only. */
bool __wrap_vsql_parent(uint64_t stmt, uint64_t *db) {
    (void)stmt;
    ++substitutions;
    *db = latest;
    return true;
}

void observed(const char *action, uint64_t db, uint64_t stmt, int rc) {
    (void)db; (void)stmt;
    printf("%s %d\n", action, rc);
}

int main(void) {
    uint64_t a, b, nested;
    assert(vive_pair(11, 47, 0, &a, &b, &nested));
    assert(substitutions == 1 && a == 11 && b == 47 && nested == 47);
    return 0;
}
