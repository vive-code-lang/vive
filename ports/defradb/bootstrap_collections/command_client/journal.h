#ifndef BOOTSTRAP_WORD_JOURNAL_H
#define BOOTSTRAP_WORD_JOURNAL_H

#include "../../bootstrap_journal/records.h"
#include <stdint.h>

struct word_request {
    uint64_t op;
    uint64_t args[5];
};

bool journal_open(const char *path);
bool journal_close(void);
enum journal_step journal_read(struct word_request *request);
enum journal_step journal_answer(const struct word_request *request, uint64_t code);

#endif
