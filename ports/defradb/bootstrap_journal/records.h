#ifndef BOOTSTRAP_JOURNAL_RECORDS_H
#define BOOTSTRAP_JOURNAL_RECORDS_H

#include <stdbool.h>
#include <stddef.h>

enum journal_step { JOURNAL_FAILED = -1, JOURNAL_TERMINAL, JOURNAL_REPLAY };

bool records_open(const char *path, const char *header, size_t width, const char *stage_pattern);
bool records_close(void);
// Read fixed-width rows under the file lock. The caller must accept each
// replayed record before reading the next one or releasing the lock.
enum journal_step records_read(void *record);
// Success means the whole record has been written and fdatasync completed.
// No file is written unless records_open selected a journal.
bool records_append(const void *record);
bool records_invalid(const char *message);

#endif
