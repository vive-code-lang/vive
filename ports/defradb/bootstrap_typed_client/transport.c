#include "../bootstrap_journal/records.h"

#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_typed_session(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t *);

static uint8_t record[256];
static size_t cursor;
static bool durable, replaying;

bool typed_begin_record(uint64_t *mode) {
    enum journal_step step = records_read(record);
    if (step == JOURNAL_FAILED) return false;
    cursor = 0;
    replaying = step == JOURNAL_REPLAY;
    if (replaying) {
        for (size_t i = (size_t)record[0] + 1; i < sizeof record; ++i) {
            if (record[i]) return records_invalid("nonzero typed record padding");
        }
        *mode = 1;
    } else {
        if (durable) memset(record, 0, sizeof record);
        *mode = durable ? 2 : 0;
    }
    return true;
}

bool typed_read_octet(uint64_t *byte) {
    if (replaying) {
        if (cursor > record[0]) return records_invalid("read past typed record");
        *byte = record[cursor++];
        return true;
    }
    int c = getchar();
    if (c == EOF && ferror(stdin)) return false;
    if (durable && c != EOF) {
        if (cursor == sizeof record) return records_invalid("typed record too long");
        record[cursor++] = (uint8_t)c;
    }
    *byte = c == EOF ? 256 : (uint64_t)c;
    return true;
}

bool typed_append_record(void) {
    return records_append(record);
}

bool typed_reject_record(void) {
    return records_invalid("checked collection refused a recorded mutation");
}

bool typed_write_octet(uint64_t byte) {
    return putchar((int)byte) != EOF;
}

bool typed_flush(void) {
    return fflush(stdout) == 0;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--journal") == 0) {
        durable = true;
        if (!records_open(argv[2], "VIVE-TYPED-JOURNAL 1\n", sizeof record, ".defradb-typed-XXXXXX")) {
            records_close();
            return 1;
        }
    } else if (argc != 1) {
        fputs("usage: typed-client [--journal PATH]\n", stderr);
        return 2;
    }
    uint8_t input[255], scratch[64], reply[137];
    uint64_t replies;
    bool ok = vive_typed_session(input, sizeof input, scratch, sizeof scratch, reply, sizeof reply, &replies);
    bool closed = records_close();
    return ok && closed ? 0 : 1;
}
