#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <sqlite3.h>

bool vive_pair(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_recover(uint64_t, uint64_t, uint64_t *);
bool vive_deeper(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vsql_open(uint64_t, uint64_t *);
bool vsql_prepare(uint64_t, uint64_t, uint64_t *);
bool vsql_close(uint64_t);
bool vsql_row(uint64_t, uint64_t *);
bool vsql_finalize(uint64_t);

void observed(const char *action, uint64_t db, uint64_t statement, int rc) {
    printf("%s %" PRIx64 " %" PRIx64 " %d\n", action, db, statement, rc);
}

int main(void) {
    printf("SQLite %s\n", sqlite3_libversion());
    for (unsigned reverse = 0; reverse < 2; ++reverse) {
        unsigned a = reverse ? 47 : 11, b = reverse ? 11 : 47;
        for (unsigned mode = 0; mode < 4; ++mode) {
            uint64_t x = 800, y = 801, z = 802;
            printf("case pair %u %u %u\n", a, b, mode);
            bool ok = vive_pair(a, b, mode, &x, &y, &z);
            assert(ok == (mode == 0 || mode == 3));
            if (ok) assert(x == a + (mode == 3) && y == b && z == a);
            else assert(x == 800 && y == 801 && z == 802);
        }
    }
    for (unsigned mode = 0; mode < 4; ++mode) {
        uint64_t value = 0;
        printf("case recover 99 %u\n", mode);
        assert(vive_recover(99, mode, &value) && value == 99);
    }
    puts("case deeper");
    uint64_t older, newer, first;
    assert(vive_deeper(59, &older, &newer, &first));
    assert(older == 59 && newer == 60 && first == 59);
    uint64_t db, stmt, value;
    puts("case native-busy");
    assert(vsql_open(37, &db) && vsql_prepare(db, 0, &stmt));
    assert(!vsql_close(db));
    assert(vsql_row(stmt, &value) && value == 37);
    assert(vsql_finalize(stmt) && vsql_close(db));
    return 0;
}
