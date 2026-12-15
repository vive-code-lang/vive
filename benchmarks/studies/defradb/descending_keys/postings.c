// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <sqlite3.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void check(int rc, int expected) {
    if (rc != expected) {
        fprintf(stderr, "unexpected SQLite status %d (wanted %d)\n", rc, expected);
        abort();
    }
}

static sqlite3_stmt *statement(sqlite3 *db, const char *sql) {
    sqlite3_stmt *stmt;
    check(sqlite3_prepare_v2(db, sql, -1, &stmt, NULL), SQLITE_OK);
    return stmt;
}

sqlite3_stmt *prepare_index(const char *path) {
    sqlite3 *db;
    check(sqlite3_open(path, &db), SQLITE_OK);
    check(sqlite3_exec(db, "PRAGMA journal_mode=DELETE; PRAGMA synchronous=FULL;"
        "CREATE TABLE posting (key BLOB NOT NULL, id INTEGER NOT NULL,"
        " PRIMARY KEY(key,id)) WITHOUT ROWID", NULL, NULL, NULL), SQLITE_OK);
    return statement(db, "INSERT INTO posting VALUES (?, ?)");
}

void begin_index(sqlite3_stmt *stmt) {
    check(sqlite3_exec(sqlite3_db_handle(stmt), "BEGIN IMMEDIATE", NULL, NULL, NULL), SQLITE_OK);
}

void insert_posting(sqlite3_stmt *stmt, const uint8_t *data, size_t len, int64_t id) {
    check(sqlite3_bind_blob64(stmt, 1, data, len, SQLITE_STATIC), SQLITE_OK);
    check(sqlite3_bind_int64(stmt, 2, id), SQLITE_OK);
    check(sqlite3_step(stmt), SQLITE_DONE);
    check(sqlite3_reset(stmt), SQLITE_OK);
    check(sqlite3_clear_bindings(stmt), SQLITE_OK);
}

void commit_index(sqlite3_stmt *stmt) {
    check(sqlite3_exec(sqlite3_db_handle(stmt), "COMMIT", NULL, NULL, NULL), SQLITE_OK);
}

sqlite3_stmt *reopen_index(sqlite3_stmt *stmt, const char *path) {
    sqlite3 *db = sqlite3_db_handle(stmt);
    check(sqlite3_finalize(stmt), SQLITE_OK);
    check(sqlite3_close(db), SQLITE_OK);
    check(sqlite3_open_v2(path, &db, SQLITE_OPEN_READONLY, NULL), SQLITE_OK);
    return statement(db, "SELECT key,id FROM posting ORDER BY key,id");
}

void expect_posting(sqlite3_stmt *stmt, const uint8_t *data, size_t len, int64_t id) {
    check(sqlite3_step(stmt), SQLITE_ROW);
    if (sqlite3_column_int64(stmt, 1) != id || sqlite3_column_type(stmt, 0) != SQLITE_BLOB ||
        (size_t)sqlite3_column_bytes(stmt, 0) != len || memcmp(sqlite3_column_blob(stmt, 0), data, len)) {
        fprintf(stderr, "wrong ordered posting\n");
        abort();
    }
}

void finish_index(sqlite3_stmt *stmt) {
    sqlite3 *db = sqlite3_db_handle(stmt);
    check(sqlite3_step(stmt), SQLITE_DONE);
    check(sqlite3_finalize(stmt), SQLITE_OK);
    check(sqlite3_close(db), SQLITE_OK);
}
