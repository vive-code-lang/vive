#ifndef BOOTSTRAP_JOURNAL_RECORDS_H
#define BOOTSTRAP_JOURNAL_RECORDS_H

#include <stdbool.h>
#include <stddef.h>

enum journal_step { JOURNAL_FAILED = -1, JOURNAL_TERMINAL, JOURNAL_REPLAY };

struct journal_format { const char *header; size_t width; };

// formats[0] is used for new files. All accepted headers have the same length.
bool records_open_formats(const char *path, const struct journal_format *formats, size_t count,
                          size_t *selected);
bool records_open(const char *path, const char *header, size_t width);
bool records_close(void);
// Read fixed-width rows under the file lock. The caller must accept each
// replayed record before reading the next one or releasing the lock.
enum journal_step records_read(void *record);
// Physical index of the record about to be read or appended in the open journal.
size_t records_position(void);
// Success means the whole record has been written and fdatasync completed.
// No file is written unless records_open selected a journal.
bool records_append(const void *record);
// Staged rows acquire their ordinals immediately. Commit before publishing
// any replies that depend on their durability.
bool records_stage(const void *record);
bool records_commit(void);
// Publish all rows together at the currently locked journal name.
bool records_publish(const char *path, const void *rows, size_t count);
bool records_invalid(const char *message);

#endif
