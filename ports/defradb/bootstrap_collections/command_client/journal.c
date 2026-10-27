#include "journal.h"

enum { RECORD_SIZE = 40 };
static bool replaying;

bool journal_open(const char *path) {
    return records_open(path, "VIVE-WORD-JOURNAL 1\n", RECORD_SIZE, ".defradb-words-XXXXXX");
}

bool journal_close(void) {
    return records_close();
}

static uint64_t load_word(const unsigned char *p) {
    uint64_t word = 0;
    for (unsigned i = 0; i < 8; ++i) word |= (uint64_t)p[i] << (8 * i);
    return word;
}

static void store_word(unsigned char *p, uint64_t word) {
    for (unsigned i = 0; i < 8; ++i) p[i] = (unsigned char)(word >> (8 * i));
}

enum journal_step journal_read(struct word_request *request) {
    unsigned char record[RECORD_SIZE];
    enum journal_step step = records_read(record);
    replaying = step == JOURNAL_REPLAY;
    if (!replaying) return step;
    request->op = load_word(record);
    for (unsigned i = 0; i < 4; ++i) request->args[i] = load_word(record + 8 * (i + 1));
    request->args[4] = 0;
    if (request->op < 1 || request->op > 4 ||
        (request->op == 1 && (request->args[1] || request->args[2] || request->args[3])) ||
        (request->op == 4 && (request->args[2] || request->args[3]))) {
        records_invalid("malformed mutation record");
        return JOURNAL_FAILED;
    }
    return JOURNAL_REPLAY;
}

enum journal_step journal_answer(const struct word_request *request, uint64_t code) {
    if (replaying) {
        if (code == 0) return JOURNAL_REPLAY;
        records_invalid("checked registry refused a recorded mutation");
        return JOURNAL_FAILED;
    }
    if (code != 0) return JOURNAL_TERMINAL;
    unsigned char record[RECORD_SIZE];
    store_word(record, request->op);
    for (unsigned i = 0; i < 4; ++i) store_word(record + 8 * (i + 1), request->args[i]);
    return records_append(record) ? JOURNAL_TERMINAL : JOURNAL_FAILED;
}
