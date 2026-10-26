#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <sqlite3.h>

/* The observer belongs to the executable witness. Each event records a real
   SQLite result and the native objects involved. */
void observed(const char *action, uint64_t db, uint64_t statement, int rc);

bool vsql_open(uint64_t tag, uint64_t *out) {
    sqlite3 *db = NULL;
    char sql[64];
    snprintf(sql, sizeof sql, "PRAGMA user_version=%" PRIu64, tag);
    int rc = sqlite3_open(":memory:", &db);
    if (rc == SQLITE_OK) rc = sqlite3_exec(db, sql, NULL, NULL, NULL);
    observed("open", (uintptr_t)db, 0, rc);
    if (rc != SQLITE_OK) { sqlite3_close(db); return false; }
    *out = (uintptr_t)db;
    return true;
}

bool vsql_prepare(uint64_t db, uint64_t mode, uint64_t *out) {
    const char *sql = mode == 0 ? "PRAGMA user_version" :
                      mode == 1 ? "SELECT abs(-9223372036854775808)" :
                      mode == 3 ? "SELECT user_version + 1 FROM pragma_user_version" : "SELECT FROM";
    sqlite3_stmt *s;
    int rc = sqlite3_prepare_v2((sqlite3 *)(uintptr_t)db, sql, -1, &s, NULL);
    observed("prepare", db, (uintptr_t)s, rc);
    if (rc != SQLITE_OK) return false;
    *out = (uintptr_t)s;
    return true;
}

bool vsql_parent(uint64_t s, uint64_t *db) {
    *db = (uintptr_t)sqlite3_db_handle((sqlite3_stmt *)(uintptr_t)s);
    return true;
}

bool vsql_row(uint64_t stmt, uint64_t *out) {
    sqlite3_stmt *s = (sqlite3_stmt *)(uintptr_t)stmt;
    int rc = sqlite3_step(s);
    observed("step", (uintptr_t)sqlite3_db_handle(s), stmt, rc);
    if (rc != SQLITE_ROW) return false;
    *out = sqlite3_column_int64(s, 0);
    return true;
}

bool vsql_finish(uint64_t stmt, uint64_t *db) {
    sqlite3_stmt *s = (sqlite3_stmt *)(uintptr_t)stmt;
    *db = (uintptr_t)sqlite3_db_handle(s);
    int rc = sqlite3_finalize(s);
    observed("finalize", *db, stmt, rc);
    return rc == SQLITE_OK;
}

bool vsql_finalize(uint64_t s) {
    uint64_t parent;
    return vsql_finish(s, &parent);
}

bool vsql_close(uint64_t db) {
    int rc = sqlite3_close((sqlite3 *)(uintptr_t)db);
    observed("close", db, 0, rc);
    return rc == SQLITE_OK;
}

bool vsql_defer(uint64_t db) {
    int rc = sqlite3_close_v2((sqlite3 *)(uintptr_t)db);
    observed("defer", db, 0, rc);
    return rc == SQLITE_OK;
}
