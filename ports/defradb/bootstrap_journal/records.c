#define _GNU_SOURCE
#include "records.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <sys/xattr.h>
#include <stdio.h>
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
    bool replaying, dirty;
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

static bool write_at(int fd, const void *data, size_t bytes, off_t offset) {
    const unsigned char *p = data;
    while (bytes) {
        ssize_t n = pwrite(fd, p, bytes, offset);
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) return io_error("write");
        if (n == 0) return records_invalid("incomplete write");
        p += n;
        bytes -= (size_t)n;
        offset += n;
    }
    return true;
}

static bool sync_file(int fd) {
    while (fdatasync(fd) < 0) {
        if (errno != EINTR) return io_error("sync");
    }
    return true;
}

static int directory(const char *path, const char **name) {
    const char *slash = strrchr(path, '/');
    *name = slash ? slash + 1 : path;
    if (!**name) { errno = EINVAL; return -1; }
    size_t length = slash ? (size_t)(slash - path) + 1 : 0;
    char parent[length + 1];
    memcpy(parent, path, length);
    parent[length] = '\0';
    return open(slash ? parent : ".", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
}

static bool same_inode(const struct stat *a, const struct stat *b) {
    return a->st_dev == b->st_dev && a->st_ino == b->st_ino;
}

// A named move can be interrupted with a substituted inode at its destination.
// Keep the intended device, inode and full target on the held directory until
// the target has been verified and the directory synced.
static const char attr_prefix[] = "user.defradb-journal.";
struct intent {
    char key[XATTR_NAME_MAX + 1];
    char value[NAME_MAX + 64];
    size_t length;
};

static void intent_key(struct intent *intent, const char *name) {
    snprintf(intent->key, sizeof intent->key, "%s%.*s", attr_prefix,
             (int)(XATTR_NAME_MAX - (sizeof attr_prefix - 1)), name);
}

static size_t expected_value(char value[NAME_MAX + 64], const char *name, const struct stat *st) {
    return (size_t)snprintf(value, NAME_MAX + 64, "VIVEJ1\n%016jx:%016jx\n%s",
                            (uintmax_t)st->st_dev, (uintmax_t)st->st_ino, name);
}

// Some Linux filesystems support anonymous files but report EOPNOTSUPP for
// every user.* lookup. Listing distinguishes absence from an unreadable intent.
static int absent_intent(int dir, const char *key) {
    char names[XATTR_LIST_MAX];
    ssize_t n = flistxattr(dir, names, sizeof names);
    if (n < 0) { io_error("list journal intents"); return -1; }
    for (const char *p = names; p < names + n; p += strlen(p) + 1) {
        if (!strcmp(p, key)) {
            records_invalid("stored journal intent cannot be read");
            return -1;
        }
    }
    return 0;
}

// Returns absent, present, or error. A marker for a different long basename
// shares this key only when the namespace prefix had to be truncated.
static int read_intent(int dir, const char *name, struct intent *intent, bool creating) {
    intent_key(intent, name);
    ssize_t n = fgetxattr(dir, intent->key, intent->value, sizeof intent->value);
    if (n < 0) {
        if (errno == ENODATA) return 0;
        if (!creating && errno == EOPNOTSUPP) return absent_intent(dir, intent->key);
        io_error("read journal intent");
        return -1;
    }
    intent->length = (size_t)n;
    enum { HEADER = sizeof "VIVEJ1\n0000000000000000:0000000000000000\n" - 1 };
    if (n <= HEADER || memcmp(intent->value, "VIVEJ1\n", 7) || intent->value[23] != ':' ||
        intent->value[HEADER - 1] != '\n' || memchr(intent->value + HEADER, '\0', (size_t)n - HEADER) ||
        memchr(intent->value + HEADER, '/', (size_t)n - HEADER)) {
        records_invalid("unrecognized journal intent");
        return -1;
    }
    for (size_t i = 7; i < HEADER - 1; ++i) {
        if (i == 23) continue;
        char c = intent->value[i];
        if ((c < '0' || c > '9') && (c < 'a' || c > 'f')) {
            records_invalid("unrecognized journal intent");
            return -1;
        }
    }
    if ((size_t)n != HEADER + strlen(name) || memcmp(intent->value + HEADER, name, strlen(name))) {
        size_t other_length = (size_t)n - HEADER;
        if (strlen(intent->key) == XATTR_NAME_MAX && other_length >= XATTR_NAME_MAX - (sizeof attr_prefix - 1) &&
            other_length <= NAME_MAX && !memcmp(intent->value + HEADER, name, XATTR_NAME_MAX - (sizeof attr_prefix - 1))) {
            if (!creating) return 0;
            records_invalid("journal intent belongs to another name");
        } else records_invalid("unrecognized journal intent owner");
        return -1;
    }
    return 1;
}

static bool matches(const struct intent *intent, const char *name, const struct stat *st) {
    char expected[NAME_MAX + 64];
    size_t n = expected_value(expected, name, st);
    return intent->length == n && !memcmp(intent->value, expected, n);
}

static bool sync_dir(int dir) {
    int r;
    do { r = fsync(dir); } while (r < 0 && errno == EINTR);
    return r == 0 || io_error("sync journal directory");
}

static bool lock_dir(int dir) {
    int r;
    do { r = flock(dir, LOCK_EX); } while (r < 0 && errno == EINTR);
    return r == 0 || io_error("lock journal directory");
}

static bool named_inode(int dir, const char *name, const struct stat *opened) {
    struct stat named;
    if (fstatat(dir, name, &named, AT_SYMLINK_NOFOLLOW) < 0) return io_error("stat journal name");
    return same_inode(&named, opened) || records_invalid("journal name changed during open");
}

// Mismatched readers refuse before waiting on a publisher. Marker changes by
// cooperating creators and recoverers are serialized on the directory inode.
static bool sync_name(int dir, const char *name, const struct stat *opened) {
    struct intent intent;
    int state = read_intent(dir, name, &intent, false);
    if (state < 0) return false;
    if (state && !matches(&intent, name, opened)) return records_invalid("journal differs from pending inode");
    if (state && !lock_dir(dir)) return false;
    if (!named_inode(dir, name, opened) || !sync_dir(dir)) return false;
    if (!state) return true;
    state = read_intent(dir, name, &intent, false);
    if (state < 0) return false;
    if (!state) return true;
    if (!matches(&intent, name, opened) || !named_inode(dir, name, opened))
        return records_invalid("journal intent changed before completion");
    if (fremovexattr(dir, intent.key) < 0) return io_error("clear journal intent");
    return sync_dir(dir);
}

static bool sync_parent(const char *path, const struct stat *opened) {
    const char *name;
    int dir = directory(path, &name);
    if (dir < 0) return io_error("open journal directory");
    bool ready = sync_name(dir, name, opened);
    if (close(dir) < 0) return io_error("close journal directory");
    return ready;
}

static void slot_name(char stage[NAME_MAX + 1], const char *name, unsigned i) {
    static const char prefix[] = ".defradb-journal-";
    snprintf(stage, NAME_MAX + 1, "%s%.*s-%u", prefix, (int)(NAME_MAX - (sizeof prefix - 1) - 2), name, i);
}

static int link_file(int fd, int dir, const char *name) {
    char path[40];
    snprintf(path, sizeof path, "/proc/self/fd/%d", fd);
    return linkat(AT_FDCWD, path, dir, name, AT_SYMLINK_FOLLOW);
}

static bool write_header(const char *header) {
    if (flock(journal.fd, LOCK_EX | LOCK_NB) < 0) return io_error("lock staging file");
    return write_at(journal.fd, header, journal.header_size, 0) && sync_file(journal.fd);
}

static bool move_stage(int dir, const char *name, const char *stage, const struct stat *held) {
    struct stat observed;
    if (fstatat(dir, stage, &observed, AT_SYMLINK_NOFOLLOW) < 0) return io_error("stat staging file");
    if (!same_inode(&observed, held)) return records_invalid("staging name changed before publication");
    if (renameat2(dir, stage, dir, name, RENAME_NOREPLACE) < 0) return io_error("publish journal");
    if (fstatat(dir, name, &observed, AT_SYMLINK_NOFOLLOW) < 0) return io_error("stat published journal");
    if (same_inode(&observed, held)) return true;
    struct stat current;
    if (fstatat(dir, name, &current, AT_SYMLINK_NOFOLLOW) < 0 || !same_inode(&observed, &current))
        return records_invalid("published journal changed again");
    if (renameat2(dir, name, dir, stage, RENAME_NOREPLACE) < 0) return io_error("restore substituted staging name");
    // The actor may still hold the original under another name. Only its open
    // descriptor can now safely publish it. An unlinked or occupied path fails.
    return link_file(journal.fd, dir, name) == 0 || io_error("publish held journal");
}

// A crash before the move can leave a synced intent and its completed stage.
// An unknown entry or intent is never removed, overwritten or used as a journal.
static bool initialize_named(int dir, const char *name, int flags, const char *header) {
    if (!lock_dir(dir)) return false;
    journal.fd = openat(dir, name, flags);
    if (journal.fd >= 0) return true;
    if (errno != ENOENT) return io_error("open competing journal");
    struct intent intent;
    int pending = read_intent(dir, name, &intent, true);
    if (pending < 0) return false;
    char stage[NAME_MAX + 1];
    struct stat held;
    for (unsigned i = 0; i < 2; ++i) {
        slot_name(stage, name, i);
        if (!strcmp(stage, name)) continue;
        if (pending) {
            int pinned = openat(dir, stage, O_PATH | O_NOFOLLOW | O_CLOEXEC);
            if (pinned < 0 && errno == ENOENT) continue;
            if (pinned < 0) return io_error("open pending journal stage");
            if (fstat(pinned, &held) < 0) {
                io_error("stat pending journal stage");
                close(pinned);
                return false;
            }
            if (!S_ISREG(held.st_mode) || !matches(&intent, name, &held)) {
                if (close(pinned) < 0) return io_error("close unrelated stage");
                continue;
            }
            char path[40];
            snprintf(path, sizeof path, "/proc/self/fd/%d", pinned);
            journal.fd = open(path, O_RDWR | O_CLOEXEC);
            if (journal.fd < 0) {
                io_error("reopen pending journal inode");
                close(pinned);
                return false;
            }
            if (close(pinned) < 0) return io_error("close pending journal handle");
            if (flock(journal.fd, LOCK_EX | LOCK_NB) < 0) return io_error("lock pending journal stage");
        } else {
            journal.fd = openat(dir, stage, flags | O_CREAT | O_EXCL, 0600);
            if (journal.fd < 0 && errno == EEXIST) continue;
            if (journal.fd < 0) return io_error("create staging file");
            if (!write_header(header)) return false;
            if (fstat(journal.fd, &held) < 0) return io_error("stat staging file");
            intent.length = expected_value(intent.value, name, &held);
            if (fsetxattr(dir, intent.key, intent.value, intent.length, XATTR_CREATE) < 0)
                return io_error("reserve journal intent");
        }
        if (!sync_dir(dir)) return false;
        return move_stage(dir, name, stage, &held);
    }
    return records_invalid(pending ? "pending journal stage unavailable" : "both journal staging names occupied");
}

static bool initialize(int dir, const char *name, int flags, const char *header) {
    journal.fd = openat(dir, ".", O_TMPFILE | O_RDWR | O_CLOEXEC, 0600);
    if (journal.fd < 0) {
        if (errno != EOPNOTSUPP && errno != EISDIR && errno != EINVAL) return io_error("open unnamed stage");
        return initialize_named(dir, name, flags, header);
    }
    struct intent intent;
    int pending = read_intent(dir, name, &intent, false);
    if (pending < 0) return false;
    if (pending) return records_invalid("pending journal inode is missing");
    if (!write_header(header)) return false;
    if (link_file(journal.fd, dir, name) == 0) return true;
    if (errno != EEXIST) return io_error("publish journal");
    int stage = journal.fd;
    journal.fd = -1;
    if (close(stage) < 0) return io_error("close staging file");
    journal.fd = openat(dir, name, flags);
    return journal.fd >= 0 || io_error("open competing journal");
}

bool records_open_formats(const char *path, const struct journal_format *formats, size_t count, size_t *selected) {
    journal.header_size = strlen(formats[0].header);
    const int flags = O_RDWR | O_CLOEXEC | O_NOFOLLOW;
    journal.fd = open(path, flags);
    if (journal.fd < 0) {
        if (errno != ENOENT) return io_error("open");
        const char *name;
        int dir = directory(path, &name);
        if (dir < 0) return io_error("open journal directory");
        bool ready = initialize(dir, name, flags, formats[0].header);
        if (close(dir) < 0) return io_error("close journal directory");
        if (!ready) return false;
    }
    if (flock(journal.fd, LOCK_EX | LOCK_NB) < 0) return io_error("lock");
    struct stat st;
    if (fstat(journal.fd, &st) < 0) return io_error("stat");
    if (!S_ISREG(st.st_mode)) return records_invalid("expected a regular file");
    journal.size = st.st_size;
    char observed[journal.header_size];
    if (journal.size < (off_t)journal.header_size) return records_invalid("missing version header");
    if (!read_at(observed, sizeof observed, 0)) return false;
    size_t i = 0;
    while (i < count && memcmp(observed, formats[i].header, sizeof observed)) ++i;
    if (i == count) return records_invalid("unknown version header");
    journal.width = formats[i].width;
    journal.limit = (off_t)journal.header_size + MAX_RECORDS * (off_t)journal.width;
    if (selected) *selected = i;
    if (journal.size > journal.limit) return records_invalid("file limit exceeded");
    journal.end = journal.size - (journal.size - (off_t)journal.header_size) % (off_t)journal.width;
    journal.cursor = (off_t)journal.header_size;
    journal.replaying = true;
    journal.dirty = false;
    return sync_parent(path, &st);
}

bool records_open(const char *path, const char *header, size_t width) {
    const struct journal_format format = {header, width};
    return records_open_formats(path, &format, 1, NULL);
}

size_t records_position(void) {
    off_t offset = journal.replaying ? journal.cursor : journal.end;
    return (size_t)(offset - (off_t)journal.header_size) / journal.width;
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
        if (!sync_file(journal.fd)) return JOURNAL_FAILED;
    }
    journal.replaying = false;
    return JOURNAL_TERMINAL;
}

static bool append(const void *record, bool sync) {
    if (journal.fd < 0) return true;
    if (journal.end == journal.limit) return records_invalid("journal is full");
    if (!write_at(journal.fd, record, journal.width, journal.end)) return false;
    if (sync && !sync_file(journal.fd)) return false;
    journal.end += journal.width;
    journal.dirty = !sync;
    return true;
}

bool records_append(const void *record) {
    return append(record, true);
}

bool records_stage(const void *record) {
    return append(record, false);
}

bool records_commit(void) {
    if (journal.dirty && !sync_file(journal.fd)) return false;
    journal.dirty = false;
    return true;
}

// Only caller-owned labels and the regular file's POSIX access ACL may be
// changed. Other filesystem-managed attributes must already match exactly.
static bool portable_attribute(const char *name) {
    return !strncmp(name, "user.", 5) || !strcmp(name, "system.posix_acl_access");
}

struct attribute_work {
    char names[XATTR_LIST_MAX];
    unsigned char source[XATTR_SIZE_MAX], target[XATTR_SIZE_MAX];
};

static bool match_attributes(int source, int target, struct attribute_work *w, bool apply) {
    ssize_t n = flistxattr(target, w->names, sizeof w->names);
    if (n < 0) return io_error("list replacement attributes");
    for (char *key = w->names; key < w->names + n; key += strlen(key) + 1) {
        if (fgetxattr(source, key, NULL, 0) >= 0) continue;
        if (errno != ENODATA) return io_error("read journal attribute");
        if (!apply || !portable_attribute(key)) return records_invalid("replacement has an extra attribute");
        if (fremovexattr(target, key) < 0) return io_error("remove inherited journal attribute");
    }
    n = flistxattr(source, w->names, sizeof w->names);
    if (n < 0) return io_error("list journal attributes");
    for (char *key = w->names; key < w->names + n; key += strlen(key) + 1) {
        ssize_t a = fgetxattr(source, key, w->source, sizeof w->source);
        if (a < 0) return io_error("read journal attribute");
        ssize_t b = fgetxattr(target, key, w->target, sizeof w->target);
        if (b < 0 && errno != ENODATA) return io_error("read replacement attribute");
        if (a == b && !memcmp(w->source, w->target, (size_t)a)) continue;
        if (!apply || !portable_attribute(key)) return records_invalid("replacement attribute differs");
        if (fsetxattr(target, key, w->source, (size_t)a, 0) < 0) return io_error("copy journal attribute");
    }
    return true;
}

static bool preserve_access(int source, int target, mode_t mode) {
    ssize_t a = flistxattr(source, NULL, 0);
    if (a < 0) return io_error("list journal attributes");
    ssize_t b = flistxattr(target, NULL, 0);
    if (b < 0) return io_error("list replacement attributes");
    struct attribute_work *w = NULL;
    bool ok = false;
    if (a || b) {
        w = malloc(sizeof *w);
        if (!w) return io_error("allocate journal attribute copy");
        if (!match_attributes(source, target, w, true)) goto done;
    }
    // Install or clear the ACL before applying its corresponding mode mask.
    if (fchmod(target, mode & 07777) < 0) { io_error("set batch mode"); goto done; }
    ok = !w || match_attributes(source, target, w, false);
done:
    free(w);
    return ok;
}

// Keep the old writer lock until the complete replacement is locked, named
// and directory-synced. The caller supplies the already validated row image.
bool records_publish(const char *path, const void *rows, size_t count) {
    if (count > MAX_RECORDS || count <= records_position()) return records_invalid("invalid batch extent");
    const char *name;
    int dir = directory(path, &name);
    if (dir < 0) return io_error("open journal directory");
    char header[journal.header_size], stage[48];
    int fd = -1, stage_dir = -1;
    struct stat old, replacement, private_dir;
    bool ok = false, anonymous = false, named = false, private_name = false;
    uint64_t nonce;
    if (!lock_dir(dir)) goto done;
    if (fstat(journal.fd, &old) < 0) { io_error("stat journal"); goto done; }
    if (!named_inode(dir, name, &old)) goto done;
    if (old.st_nlink != 1) { records_invalid("batch requires one journal name"); goto done; }
    if (getentropy(&nonce, sizeof nonce) < 0) { io_error("choose batch name"); goto done; }
    snprintf(stage, sizeof stage, ".defradb-batch-%016jx", (uintmax_t)nonce);
    // The fallback inode has a name while we write it. Even a reader allowed
    // by the final file ACL must not be able to open that speculative image.
    if (mkdirat(dir, stage, 0700) < 0) { io_error("create private batch directory"); goto done; }
    stage_dir = openat(dir, stage, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (stage_dir < 0 || fstat(stage_dir, &private_dir) < 0) { io_error("open private batch directory"); goto done; }
    if ((private_dir.st_mode & 0077) || private_dir.st_uid != geteuid()) {
        records_invalid("batch staging directory is not private"); goto done;
    }
    private_name = true;
    fd = openat(stage_dir, ".", O_TMPFILE | O_RDWR | O_CLOEXEC, 0600);
    if (fd >= 0) anonymous = true;
    else {
        if (errno != EOPNOTSUPP && errno != EISDIR && errno != EINVAL) { io_error("open unnamed batch"); goto done; }
        fd = openat(stage_dir, "image", O_RDWR | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
        if (fd < 0) { io_error("create batch image"); goto done; }
        named = true;
    }
    if (fstat(fd, &replacement) < 0 || flock(fd, LOCK_EX | LOCK_NB) < 0) { io_error("lock batch image"); goto done; }
    if (!read_at(header, sizeof header, 0) || !write_at(fd, header, sizeof header, 0) ||
        !write_at(fd, rows, count * journal.width, journal.header_size)) goto done;
    if ((old.st_uid != replacement.st_uid || old.st_gid != replacement.st_gid) &&
        fchown(fd, old.st_uid, old.st_gid) < 0) { io_error("set batch owner"); goto done; }
    if (!preserve_access(journal.fd, fd, old.st_mode)) goto done;
    if (fstat(fd, &replacement) < 0) { io_error("stat batch metadata"); goto done; }
    if (old.st_mode != replacement.st_mode || old.st_uid != replacement.st_uid || old.st_gid != replacement.st_gid) {
        records_invalid("replacement ownership or mode differs");
        goto done;
    }
    int synced;
    do { synced = fsync(fd); } while (synced < 0 && errno == EINTR);
    if (synced < 0) { io_error("sync batch metadata and data"); goto done; }
    if (anonymous) {
        if (link_file(fd, stage_dir, "image") < 0) { io_error("name batch image"); goto done; }
        named = true;
    }
    if (!named_inode(dir, stage, &private_dir) || !named_inode(stage_dir, "image", &replacement) ||
        !named_inode(dir, name, &old)) goto done;
    if (renameat2(stage_dir, "image", dir, name, RENAME_EXCHANGE) < 0) { io_error("publish batch image"); goto done; }
    named = false; // The stage now names the displaced inode.
    if (!named_inode(dir, name, &replacement)) goto done;
    if (!named_inode(stage_dir, "image", &old)) {
        // Preserve a substituted destination rather than removing it.
        if (renameat2(stage_dir, "image", dir, name, RENAME_EXCHANGE) == 0) named = true;
        goto done;
    }
    int previous = journal.fd;
    journal.fd = fd; // Keep the named inode locked even if its directory sync fails.
    fd = -1;
    if (unlinkat(stage_dir, "image", 0) < 0) io_error("remove previous batch image");
    else if (sync_dir(stage_dir) && named_inode(dir, stage, &private_dir)) {
        if (unlinkat(dir, stage, AT_REMOVEDIR) < 0) io_error("remove private batch directory");
        else {
            private_name = false;
            if (sync_dir(dir)) {
                journal.end = (off_t)journal.header_size + (off_t)(count * journal.width);
                ok = true;
            }
        }
    }
    if (close(previous) < 0) ok = io_error("close previous journal");
done:
    if (named && fd >= 0 && fstat(fd, &replacement) == 0 && named_inode(stage_dir, "image", &replacement))
        unlinkat(stage_dir, "image", 0);
    if (private_name && named_inode(dir, stage, &private_dir)) unlinkat(dir, stage, AT_REMOVEDIR);
    if (fd >= 0) close(fd);
    if (stage_dir >= 0) close(stage_dir);
    close(dir);
    return ok;
}
