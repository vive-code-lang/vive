#include "../bootstrap_journal/records.h"
#include "../natural_blockstore/counter_command.h"
#include "canonical_transport.h"

#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_typed_session(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_typed_record(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

enum { PAYLOAD_SIZE = 256, FRAME_SIZE = 262 };
static uint8_t frame[FRAME_SIZE];
static uint8_t *record = frame;
static size_t cursor;
static bool durable, replaying, version_two, canonical;

static bool envelope(size_t position, bool writing) {
    uint64_t status;
    if (!vive_typed_record(frame, sizeof frame, position, writing, &status))
        return records_invalid("invalid typed record envelope");
    if (status == 1) return records_invalid("typed record position mismatch");
    if (status == 2) return records_invalid("typed record checksum mismatch");
    return true;
}

bool typed_begin_record(uint64_t *mode) {
    if (canonical) {
        if (!canonical_next(&replaying)) return false;
        cursor = 0;
        *mode = replaying ? 3 : 4;
        return true;
    }
    size_t position = version_two ? records_position() : 0;
    enum journal_step step = records_read(frame);
    if (step == JOURNAL_FAILED) return false;
    cursor = 0;
    replaying = step == JOURNAL_REPLAY;
    if (replaying) {
        if (version_two && !envelope(position, false)) return false;
        for (size_t i = (size_t)record[0] + 1; i < PAYLOAD_SIZE; ++i) {
            if (record[i]) return records_invalid("nonzero typed record padding");
        }
        *mode = 1;
    } else {
        if (durable) memset(frame, 0, sizeof frame);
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
    if ((durable || canonical) && c != EOF) {
        if (cursor == PAYLOAD_SIZE) return records_invalid("typed record too long");
        record[cursor++] = (uint8_t)c;
    }
    *byte = c == EOF ? 256 : (uint64_t)c;
    return true;
}

bool typed_append_record(void) {
    if (version_two && !envelope(records_position(), true)) return false;
    return records_append(frame);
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
    if (argc > 3 && !strcmp(argv[1], "--canonical"))
        return natural_counter_command(argv[2], argc - 3, argv + 3);
    enum { NATURAL_SCRATCH = 4224 };
    uint8_t input[UINT8_MAX], scratch[NATURAL_SCRATCH + CANONICAL_TRANSFER_BYTES + CANONICAL_COMMAND_BYTES], reply[UINT8_MAX];
    if (argc == 3 && strcmp(argv[1], "--journal") == 0) {
        durable = true;
        static const struct journal_format formats[] = {
            {"VIVE-TYPED-JOURNAL 2\n", FRAME_SIZE},
            {"VIVE-TYPED-JOURNAL 1\n", PAYLOAD_SIZE},
        };
        size_t selected;
        if (!records_open_formats(argv[2], formats, 2, &selected)) {
            records_close();
            return 1;
        }
        version_two = selected == 0;
        if (version_two) record = frame + 2;
    } else if (argc == 3 && strcmp(argv[1], "--canonical") == 0) {
        canonical = true;
        if (!canonical_open(argv[2], record, scratch + NATURAL_SCRATCH)) return 1;
    } else if (argc != 1) {
        fputs("usage: typed-client [--journal PATH | --canonical PATH]\n", stderr);
        return 2;
    }
    uint64_t replies;
    bool ok = vive_typed_session(input, sizeof input, scratch, sizeof scratch, reply, sizeof reply, &replies);
    bool closed = canonical ? canonical_close() : records_close();
    return ok && closed ? 0 : 1;
}
