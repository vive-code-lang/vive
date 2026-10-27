#define _GNU_SOURCE
#include "records.h"

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

enum { MAX_RECORDS = 4096 };
static struct {
    int fd;
    size_t header_size, width;
    off_t limit;
    off_t cursor, end, size;
    bool replaying;
} journal = {.fd = -1};

bool records_invalid(const char *message) {
    fprintf(stderr, "journal: %s\n", message);
    return false;
}

static bool io_error(const char *operation) {
    fprintf(stderr, "journal: %s: %s\n", operation, strerror(errno));
    return false;
}

static bool read_at(void *data, size_t bytes, off_t offset) {
    unsigned char *p = data;
    while (bytes) {
        ssize_t n = pread(journal.fd, p, bytes, offset);
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) return io_error("read");
        if (n == 0) return records_invalid("incomplete read");
        p += n;
        bytes -= (size_t)n;
        offset += n;
    }
    return true;
}

static bool write_at(const void *data, size_t bytes, off_t offset) {
    const unsigned char *p = data;
    while (bytes) {
        ssize_t n = pwrite(journal.fd, p, bytes, offset);
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) return io_error("write");
        if (n == 0) return records_invalid("incomplete write");
        p += n;
        bytes -= (size_t)n;
        offset += n;
    }
    return true;
}

static bool sync_file(void) {
    while (fdatasync(journal.fd) < 0) {
        if (errno != EINTR) return io_error("sync");
    }
    return true;
}

// Publish a complete, already-locked inode. A competing creator can only open
// that complete file, and a killed initializer cannot leave an empty target.
static bool initialize(const char *path, int flags, const char *header, const char *pattern) {
    size_t pattern_size = strlen(pattern) + 1;
    const char *slash = strrchr(path, '/');
    size_t prefix = slash ? (size_t)(slash - path) + 1 : 0;
    char *stage = malloc(prefix + pattern_size);
    if (!stage) return io_error("allocate staging name");
    memcpy(stage, path, prefix);
    memcpy(stage + prefix, pattern, pattern_size);
    journal.fd = mkostemp(stage, O_CLOEXEC | O_NOFOLLOW);
    if (journal.fd < 0) {
        free(stage);
        return io_error("create staging file");
    }
    bool ready = flock(journal.fd, LOCK_EX | LOCK_NB) == 0 || io_error("lock staging file");
    ready = ready && write_at(header, journal.header_size, 0) && sync_file();
    bool exists = false;
    if (ready && link(stage, path) < 0) {
        exists = errno == EEXIST;
        if (!exists) io_error("publish");
        ready = false;
    }
    bool removed = unlink(stage) == 0 || io_error("remove staging name");
    free(stage);
    if (!removed) return false;
    if (!exists) return ready;

    int staging_fd = journal.fd;
    journal.fd = -1;
    if (close(staging_fd) < 0) return io_error("close staging file");
    journal.fd = open(path, flags);
    return journal.fd >= 0 || io_error("open competing journal");
}

bool records_open(const char *path, const char *header, size_t width, const char *pattern) {
    journal.header_size = strlen(header);
    journal.width = width;
    journal.limit = (off_t)journal.header_size + MAX_RECORDS * (off_t)width;
    const int flags = O_RDWR | O_CLOEXEC | O_NOFOLLOW;
    journal.fd = open(path, flags);
    if (journal.fd < 0) {
        if (errno != ENOENT) return io_error("open");
        if (!initialize(path, flags, header, pattern)) return false;
    }
    if (flock(journal.fd, LOCK_EX | LOCK_NB) < 0) return io_error("lock");
    struct stat st;
    if (fstat(journal.fd, &st) < 0) return io_error("stat");
    if (!S_ISREG(st.st_mode)) return records_invalid("expected a regular file");
    journal.size = st.st_size;
    char observed[journal.header_size];
    if (journal.size < (off_t)journal.header_size) return records_invalid("missing version header");
    if (!read_at(observed, sizeof observed, 0)) return false;
    if (memcmp(observed, header, sizeof observed)) return records_invalid("unknown version header");
    if (journal.size > journal.limit) return records_invalid("file limit exceeded");
    journal.end = journal.size - (journal.size - (off_t)journal.header_size) % (off_t)journal.width;
    journal.cursor = (off_t)journal.header_size;
    journal.replaying = true;
    return true;
}

bool records_close(void) {
    return journal.fd < 0 || close(journal.fd) == 0 || io_error("close");
}

enum journal_step records_read(void *record) {
    if (!journal.replaying) return JOURNAL_TERMINAL;
    if (journal.cursor < journal.end) {
        if (!read_at(record, journal.width, journal.cursor)) return JOURNAL_FAILED;
        journal.cursor += journal.width;
        return JOURNAL_REPLAY;
    }
    // Trim only after the caller has accepted every complete record.
    if (journal.size != journal.end) {
        if (ftruncate(journal.fd, journal.end) < 0) {
            io_error("trim");
            return JOURNAL_FAILED;
        }
        if (!sync_file()) return JOURNAL_FAILED;
    }
    journal.replaying = false;
    return JOURNAL_TERMINAL;
}

bool records_append(const void *record) {
    if (journal.fd < 0) return true;
    if (journal.end == journal.limit) return records_invalid("journal is full");
    if (!write_at(record, journal.width, journal.end) || !sync_file()) return false;
    journal.end += journal.width;
    return true;
}
