#include "../bootstrap_journal/records.h"
#include "../natural_blockstore/counter_command.h"
#include "canonical_transport.h"

#include <errno.h>
#include <stdint.h>
#include <stdlib.h>
#include <unistd.h>
#include <stdio.h>
#include <string.h>

bool vive_typed_session(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_typed_record(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

enum { PAYLOAD_SIZE = 256, FRAME_SIZE = 262 };
static uint8_t frame[FRAME_SIZE];
static uint8_t *record = frame;
static size_t cursor;
static bool durable, replaying, version_two, canonical;

/* All complete replies from one input read may share a durability barrier.
   Publish them before any potentially blocking read, even mid-request. */
static struct {
    bool enabled, failed;
    uint8_t input[BUFSIZ], *replies;
    size_t next, end, used, capacity;
} group;

static bool publish_group(void) {
    if (group.failed) return false;
    if (!group.used) return true;
    if (!records_commit() || fwrite(group.replies, 1, group.used, stdout) != group.used ||
        fflush(stdout) != 0) {
        group.failed = true;
        return false;
    }
    group.used = 0;
    return true;
}

static bool input_octet(uint64_t *out) {
    if (!group.enabled) {
        int c = getchar();
        if (c == EOF && ferror(stdin)) return false;
        *out = c == EOF ? 256 : (uint64_t)c;
        return true;
    }
    if (group.next == group.end) {
        if (!publish_group()) return false;
        ssize_t n;
        do n = read(STDIN_FILENO, group.input, sizeof group.input); while (n < 0 && errno == EINTR);
        if (n < 0) return false;
        if (n == 0) { *out = 256; return true; }
        group.next = 0;
        group.end = (size_t)n;
    }
    *out = group.input[group.next++];
    return true;
}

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
    if (!input_octet(byte)) return false;
    if ((durable || canonical) && *byte != 256) {
        if (cursor == PAYLOAD_SIZE) return records_invalid("typed record too long");
        record[cursor++] = (uint8_t)*byte;
    }
    return true;
}

bool typed_append_record(void) {
    if (version_two && !envelope(records_position(), true)) return false;
    return group.enabled ? records_stage(frame) : records_append(frame);
}

bool typed_reject_record(void) {
    return records_invalid("checked collection refused a recorded mutation");
}

bool typed_send_reply(const uint8_t *body, size_t size) {
    if (size > UINT8_MAX) return false;
    if (!group.enabled)
        return putchar((int)size) != EOF && (!size || fwrite(body, 1, size, stdout) == size) && fflush(stdout) == 0;
    size_t needed = group.used + 1 + size;
    if (needed > group.capacity) {
        size_t capacity = needed > 2 * group.capacity ? needed : 2 * group.capacity;
        uint8_t *data = realloc(group.replies, capacity);
        if (!data) return false;
        group.replies = data;
        group.capacity = capacity;
    }
    group.replies[group.used++] = (uint8_t)size;
    if (size) memcpy(group.replies + group.used, body, size);
    group.used += size;
    return group.next < group.end || publish_group();
}

int main(int argc, char **argv) {
    if (argc > 3 && !strcmp(argv[1], "--canonical"))
        return natural_counter_command(argv[2], argc - 3, argv + 3);
    enum { NATURAL_SCRATCH = 4224 };
    uint8_t input[UINT8_MAX], scratch[NATURAL_SCRATCH + CANONICAL_TRANSFER_BYTES + CANONICAL_COMMAND_BYTES], reply[UINT8_MAX];
    group.enabled = argc == 4 && !strcmp(argv[1], "--journal") && !strcmp(argv[3], "--group-commit");
    if (group.enabled || (argc == 3 && !strcmp(argv[1], "--journal"))) {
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
        fputs("usage: typed-client [--journal PATH [--group-commit] | --canonical PATH]\n", stderr);
        return 2;
    }
    uint64_t replies;
    bool ok = vive_typed_session(input, sizeof input, scratch, sizeof scratch, reply, sizeof reply, &replies);
    if (group.enabled && !publish_group()) ok = false;
    free(group.replies);
    bool closed = canonical ? canonical_close() : records_close();
    return ok && closed ? 0 : 1;
}
